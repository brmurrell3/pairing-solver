/* The C interface (spec §3.4): opaque handles in, flat structs and arrays in, results out
 * through accessors, and a status code on every call that can fail. Money is integer
 * millionths of a dollar, as in pairing::Money; no C++ type crosses the boundary. Every
 * exception is caught here and reported as a status, with its message in
 * pairing_last_error() (per thread). Handles are not thread-safe; use one per thread. */

#ifndef PAIRING_C_API_H
#define PAIRING_C_API_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef enum {
    PAIRING_OK = 0,
    PAIRING_INVALID_ARGUMENT = 1, /* a null pointer, a bad date, an out-of-range index */
    PAIRING_ERROR = 2             /* anything else the library threw */
} pairing_status;

/* Enums take the values of their C++ counterparts in pairing/model.hpp. */
enum { PAIRING_EQUITY = 0, PAIRING_NARROW_INDEX = 1, PAIRING_BROAD_INDEX = 2 };
enum { PAIRING_CALL = 0, PAIRING_PUT = 1 };
enum { PAIRING_AMERICAN = 0, PAIRING_EUROPEAN = 1 };
enum { PAIRING_LISTED = 0, PAIRING_OTC = 1 };

typedef struct {
    int32_t year, month, day; /* day 0: a month-only expiration */
} pairing_date;

typedef struct {
    const char* underlying;
    int32_t product, type, style, listing;
    int64_t strike_micros; /* per unit of the underlying */
    pairing_date expiry;
    int64_t deliverable;   /* shares, or the index multiplier; 0 means 100 */
    int64_t quantity;      /* contracts; positive long, negative short */
    int64_t value_micros;  /* mark per unit of the underlying */
} pairing_option_leg;

typedef struct {
    const pairing_option_leg* options;
    size_t option_count;
    int64_t stock_shares; /* positive long, negative short, 0 none */
    int64_t stock_price_micros;
    int64_t underlying_micros;
    pairing_date as_of;
} pairing_portfolio;

/* Zero in any field keeps the library default (rel_gap 1%, 20,000 nodes, whole contracts).
 * exact = 1 sets rel_gap to 0. */
typedef struct {
    double rel_gap;
    int64_t node_limit;
    int64_t lots_per_contract;
    int32_t exact;
} pairing_options;

typedef struct pairing_rules pairing_rules;
typedef struct pairing_solution pairing_solution;
typedef struct pairing_book pairing_book;

const char* pairing_last_error(void);

/* The default rule set (docs/rules.md). pairing_rules_load reads a TOML file and returns
 * PAIRING_ERROR if the library was built without toml++. */
pairing_status pairing_rules_default(pairing_rules** out);
pairing_status pairing_rules_load(const char* path, pairing_rules** out);
void pairing_rules_free(pairing_rules* rules);

/* The lowest requirement (pairing::solve), or the greedy baseline. options may be null.
 * Positions in the solution index into the portfolio as passed. */
pairing_status pairing_solve(const pairing_portfolio* portfolio, const pairing_rules* rules,
                             const pairing_options* options, pairing_solution** out);
pairing_status pairing_greedy(const pairing_portfolio* portfolio, const pairing_rules* rules,
                              pairing_solution** out);
void pairing_solution_free(pairing_solution* solution);

int64_t pairing_solution_total(const pairing_solution* s);          /* micros */
int64_t pairing_solution_all_standalone(const pairing_solution* s); /* micros */
double pairing_solution_bound(const pairing_solution* s);           /* dollars; proven lower bound */
double pairing_solution_proven_gap(const pairing_solution* s);
int32_t pairing_solution_optimal(const pairing_solution* s); /* 0: stopped at the node limit */
size_t pairing_solution_structure_count(const pairing_solution* s);
/* Kind name as kind_name() gives it ("spread", "straddle", ...), and the requirement. */
pairing_status pairing_solution_structure(const pairing_solution* s, size_t i, const char** kind,
                                          int64_t* requirement_micros, size_t* leg_count);
/* position: index into the portfolio's options, or -1 for the stock line; quantity: lots
 * of the option (contracts unless lots_per_contract > 1), or shares. */
pairing_status pairing_solution_structure_leg(const pairing_solution* s, size_t i, size_t leg, int32_t* position,
                                              int64_t* quantity);
size_t pairing_solution_residual_count(const pairing_solution* s);
pairing_status pairing_solution_residual(const pairing_solution* s, size_t i, int32_t* position, int64_t* quantity,
                                         int64_t* requirement_micros);
/* What one more contract (or share) of a position adds to the requirement, dollars. */
pairing_status pairing_solution_shadow(const pairing_solution* s, int32_t position, double* dollars);

/* A pre-trade check (pairing::Book). Orders are arrays of option legs plus stock shares,
 * filled together; legs on one series are netted. A Book's solutions index into its own
 * canonical order, which pairing_book_option reads back. */
pairing_status pairing_book_create(const pairing_portfolio* portfolio, const pairing_rules* rules,
                                   const pairing_options* options, pairing_book** out);
void pairing_book_free(pairing_book* book);
int64_t pairing_book_total(const pairing_book* book); /* micros */
size_t pairing_book_option_count(const pairing_book* book);
/* The underlying string stays valid until the book changes. */
pairing_status pairing_book_option(const pairing_book* book, size_t i, pairing_option_leg* out);
pairing_status pairing_book_what_if(pairing_book* book, const pairing_option_leg* legs, size_t leg_count,
                                    int64_t stock_shares, pairing_solution** out);
pairing_status pairing_book_bounds(pairing_book* book, const pairing_option_leg* legs, size_t leg_count,
                                   int64_t stock_shares, double* lower_dollars, int64_t* upper_micros);
pairing_status pairing_book_fits(pairing_book* book, const pairing_option_leg* legs, size_t leg_count,
                                 int64_t stock_shares, int64_t limit_micros, int32_t* fits);
pairing_status pairing_book_fill(pairing_book* book, const pairing_option_leg* legs, size_t leg_count,
                                 int64_t stock_shares);
/* New marks: the underlying's price, the date, and values for the series in marks
 * (quantities ignored). Re-solves the book cold. */
pairing_status pairing_book_update_marks(pairing_book* book, int64_t underlying_micros, pairing_date as_of,
                                         const pairing_option_leg* marks, size_t mark_count);

#ifdef __cplusplus
}
#endif

#endif
