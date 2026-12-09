/* The C interface from C11: a solve, a greedy baseline, a Book with one- and several-leg
 * orders, and the error path. Built as C, so the header must stay C. */

#include <stdio.h>
#include <string.h>

#include "pairing/c_api.h"

static int failures = 0, checks = 0;

#define CHECK(cond)                                                       \
    do {                                                                  \
        ++checks;                                                         \
        if (!(cond)) {                                                    \
            ++failures;                                                   \
            fprintf(stderr, "%s:%d: failed: %s\n", __FILE__, __LINE__, #cond); \
        }                                                                 \
    } while (0)

#define DOLLARS(d) ((int64_t)((d) * 1000000.0 + 0.5))

static pairing_option_leg option(int type, double strike, int month, int64_t quantity, double value) {
    pairing_option_leg l;
    memset(&l, 0, sizeof l);
    l.underlying = "XYZ";
    l.type = type;
    l.strike_micros = DOLLARS(strike);
    l.expiry.year = 2026;
    l.expiry.month = month;
    l.expiry.day = 17;
    l.quantity = quantity;
    l.value_micros = DOLLARS(value);
    return l;
}

int main(void) {
    /* An iron condor (one group's loss is the larger wing) and a covered call. */
    pairing_option_leg legs[6];
    legs[0] = option(PAIRING_PUT, 90, 4, 2, 0.80);
    legs[1] = option(PAIRING_PUT, 95, 4, -2, 1.90);
    legs[2] = option(PAIRING_CALL, 105, 4, -2, 2.10);
    legs[3] = option(PAIRING_CALL, 110, 4, 2, 0.70);
    legs[4] = option(PAIRING_CALL, 105, 6, -1, 3.40);
    legs[5] = option(PAIRING_CALL, 115, 6, 1, 1.10);
    pairing_portfolio p;
    memset(&p, 0, sizeof p);
    p.options = legs;
    p.option_count = 6;
    p.stock_shares = 100;
    p.stock_price_micros = DOLLARS(100);
    p.underlying_micros = DOLLARS(100);
    p.as_of.year = 2026;
    p.as_of.month = 1;
    p.as_of.day = 15;

    pairing_rules* rules = NULL;
    CHECK(pairing_rules_default(&rules) == PAIRING_OK);

    pairing_options exact;
    memset(&exact, 0, sizeof exact);
    exact.exact = 1;
    pairing_solution* s = NULL;
    CHECK(pairing_solve(&p, rules, &exact, &s) == PAIRING_OK);
    const int64_t total = pairing_solution_total(s);
    CHECK(total > 0);
    CHECK(total < pairing_solution_all_standalone(s));
    CHECK(pairing_solution_optimal(s) == 1);
    CHECK(pairing_solution_proven_gap(s) < 1e-9);

    /* Structures and residuals add up to the total, and every leg points into the portfolio. */
    int64_t sum = 0;
    for (size_t i = 0; i < pairing_solution_structure_count(s); ++i) {
        const char* kind = NULL;
        int64_t req = 0;
        size_t n = 0;
        CHECK(pairing_solution_structure(s, i, &kind, &req, &n) == PAIRING_OK);
        CHECK(kind != NULL && n > 0);
        sum += req;
        for (size_t k = 0; k < n; ++k) {
            int32_t pos = 0;
            int64_t q = 0;
            CHECK(pairing_solution_structure_leg(s, i, k, &pos, &q) == PAIRING_OK);
            CHECK(pos >= -1 && pos < 6 && q > 0);
        }
    }
    for (size_t i = 0; i < pairing_solution_residual_count(s); ++i) {
        int32_t pos = 0;
        int64_t q = 0, req = 0;
        CHECK(pairing_solution_residual(s, i, &pos, &q, &req) == PAIRING_OK);
        sum += req;
    }
    CHECK(sum == total);
    double shadow = 0;
    CHECK(pairing_solution_shadow(s, 0, &shadow) == PAIRING_OK);
    CHECK(pairing_solution_shadow(s, 6, &shadow) == PAIRING_INVALID_ARGUMENT);

    pairing_solution* g = NULL;
    CHECK(pairing_greedy(&p, rules, &g) == PAIRING_OK);
    CHECK(pairing_solution_total(g) >= total);

    /* A Book: the empty order changes nothing; a one-leg and a four-leg order agree with
     * bounds and fits, and fill moves the book to the new positions. */
    pairing_book* book = NULL;
    CHECK(pairing_book_create(&p, rules, &exact, &book) == PAIRING_OK);
    CHECK(pairing_book_total(book) == total);
    CHECK(pairing_book_option_count(book) == 6);
    pairing_option_leg first;
    CHECK(pairing_book_option(book, 0, &first) == PAIRING_OK);
    CHECK(strcmp(first.underlying, "XYZ") == 0);

    pairing_solution* w = NULL;
    CHECK(pairing_book_what_if(book, NULL, 0, 0, &w) == PAIRING_OK);
    CHECK(pairing_solution_total(w) == total);
    pairing_solution_free(w);

    pairing_option_leg condor[4];
    condor[0] = option(PAIRING_PUT, 85, 6, 1, 0.60);
    condor[1] = option(PAIRING_PUT, 90, 6, -1, 1.20);
    condor[2] = option(PAIRING_CALL, 110, 6, -1, 1.90);
    condor[3] = option(PAIRING_CALL, 120, 6, 1, 0.50);
    for (size_t n = 1; n <= 4; n += 3) {
        CHECK(pairing_book_what_if(book, condor, n, 0, &w) == PAIRING_OK);
        const int64_t after = pairing_solution_total(w);
        double lower = 0;
        int64_t upper = 0;
        CHECK(pairing_book_bounds(book, condor, n, 0, &lower, &upper) == PAIRING_OK);
        CHECK(lower <= after / 1e6 + 1e-6);
        CHECK(upper >= after);
        int32_t fits = -1;
        CHECK(pairing_book_fits(book, condor, n, 0, after, &fits) == PAIRING_OK);
        CHECK(fits == 1);
        CHECK(pairing_book_fits(book, condor, n, 0, after - 10000, &fits) == PAIRING_OK);
        CHECK(fits == 0);
        pairing_solution_free(w);
    }
    CHECK(pairing_book_fill(book, condor, 4, -100) == PAIRING_OK);
    CHECK(pairing_book_option_count(book) == 10);
    CHECK(pairing_book_update_marks(book, DOLLARS(101), p.as_of, condor, 1) == PAIRING_OK);

    /* Errors: a status and a message, never a crash. */
    CHECK(pairing_solve(NULL, rules, NULL, &s) == PAIRING_INVALID_ARGUMENT);
    CHECK(strlen(pairing_last_error()) > 0);
    legs[0].type = 7;
    pairing_solution* bad = NULL;
    CHECK(pairing_solve(&p, rules, NULL, &bad) == PAIRING_INVALID_ARGUMENT);
    CHECK(bad == NULL);

    pairing_book_free(book);
    pairing_solution_free(g);
    pairing_solution_free(s);
    pairing_rules_free(rules);
    printf("c_api: %d checks, %d failed\n", checks, failures);
    return failures != 0;
}
