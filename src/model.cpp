#include "pairing/model.hpp"

#include <algorithm>
#include <charconv>
#include <stdexcept>

namespace pairing {

namespace {

int parse_int(std::string_view s, std::string_view whole) {
    int v = 0;
    auto [p, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
    if (ec != std::errc() || p != s.data() + s.size()) throw std::invalid_argument("bad date: " + std::string(whole));
    return v;
}

int days_in_month(int year, int month) {
    static constexpr int days[] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
    bool leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
    return month == 2 && leap ? 29 : days[month - 1];
}

}  // namespace

Date Date::parse(std::string_view s) {
    Date d;
    if (s.size() != 7 && s.size() != 10) throw std::invalid_argument("bad date: " + std::string(s));
    if (s[4] != '-' || (s.size() == 10 && s[7] != '-')) throw std::invalid_argument("bad date: " + std::string(s));
    d.year = parse_int(s.substr(0, 4), s);
    d.month = parse_int(s.substr(5, 2), s);
    if (d.month < 1 || d.month > 12) throw std::invalid_argument("bad date: " + std::string(s));
    if (s.size() == 10) {
        d.day = parse_int(s.substr(8, 2), s);
        if (d.day < 1 || d.day > days_in_month(d.year, d.month)) throw std::invalid_argument("bad date: " + std::string(s));
    }
    return d;
}

Date add_months(Date d, int months) {
    int m = d.year * 12 + (d.month - 1) + months;
    Date out{m / 12, m % 12 + 1, d.day};
    if (out.day > 0) out.day = std::min(out.day, days_in_month(out.year, out.month));
    return out;
}

}  // namespace pairing
