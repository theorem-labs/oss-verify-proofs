(* [comment removed for export]






















































 *)
From Stdlib Require Import ZArith List Lia Bool String Ascii.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(* ================================================================= *)
(** ** Arguments, characters, digit strings *)
(* ================================================================= *)

Inductive parg : Type := PA_s (s : list Z) | PA_i (i : Z) | PA_u (u : Z) | PA_g (d : Z) | PA_li (i : Z) | PA_lu (u : Z).

Definition is_digit (c : Z) : bool := (48 <=? c) && (c <=? 57).

(** pop_arg's type codes (musl's enum: PTR INT UINT ULLONG LONG ULONG LLONG DBL) and the parser
    states BARE LPRE LLPRE of the type-specifier state machine *)
Definition T_PTR : Z := 9.  Definition T_INT : Z := 10.  Definition T_UINT : Z := 11.  Definition T_DBL : Z := 25.
Definition T_ULLONG : Z := 12.  Definition T_LONG : Z := 13.  Definition T_ULONG : Z := 14.  Definition T_LLONG : Z := 19.
Definition BARE : Z := 0.  Definition LPRE : Z := 1.  Definition LLPRE : Z := 2.

(** FLAGMASK = ALT_FORM|ZERO_PAD|LEFT_ADJ|PAD_POS|MARK_POS|GROUPED =         *)
Definition FLAGMASK : Z := 75913.

(** digits of x >= 0 in base [base], most significant first, [] for 0
    (fmt_u / fmt_x write them backwards below z); [dig v] renders one digit *)
Fixpoint digits_aux (fuel : nat) (base : Z) (dig : Z -> Z) (x : Z) (acc : list Z) : list Z :=
  match fuel with
  | O => acc
  | S fuel' => if x =? 0 then acc else digits_aux fuel' base dig (x / base) (dig (x mod base) :: acc)
  end.
(** fmt_u: '0'+x%10 ; a uintmax_t has at most 20 decimal digits *)
Definition dec_digits (x : Z) : list Z := digits_aux 20 10 (fun v => 48 + v) x [].
(** fmt_x: xdigits[x&15]|lower, xdigits = "0123456789ABCDEF", lower = t&32 *)
Definition XDIGITS : list Z := [48; 49; 50; 51; 52; 53; 54; 55; 56; 57; 65; 66; 67; 68; 69; 70].
Definition hex_digits (lower : Z) (x : Z) : list Z := digits_aux 16 16 (fun v => Z.lor (znth XDIGITS v) lower) x [].

(* ================================================================= *)
(** ** Parsing one directive (pure; [None] = unmodelled, see the header) *)
(* ================================================================= *)

(** the literal run: bytes up to the first NUL or '%' *)
Fixpoint lit_run (s : list Z) : list Z :=
  match s with
  | [] => []
  | c :: s' => if (c =? 0) || (c =? 37) then [] else c :: lit_run s'
  end.

(** flags: for (fl=0; c-' '<32U && (FLAGMASK & 1<<(c-' ')); s++) fl |= 1<<(c-' ') *)
Definition flag_bit (c : Z) : option Z :=
  if (32 <=? c) && (c <? 64) && negb (Z.land FLAGMASK (Z.shiftl 1 (c - 32)) =? 0)
  then Some (Z.shiftl 1 (c - 32)) else None.
Fixpoint parse_flags (s : list Z) (fl : Z) {struct s} : Z * list Z :=
  match s with
  | [] => (fl, s)
  | c :: s' => match flag_bit c with
               | Some b => parse_flags s' (Z.lor fl b)
               | None => (fl, s)
               end
  end.

(** getint: decimal with musl's overflow test (i > INT_MAX/10U || d > INT_MAX-10*i);
    [None] on overflow (the directive is then unmodelled) *)
Fixpoint getint (s : list Z) (i : Z) {struct s} : option (Z * list Z) :=
  match s with
  | [] => Some (i, s)
  | c :: s' => if is_digit c then
                 if (214748364 <? i) || (INT_MAX - 10 * i <? c - 48) then None
                 else getint s' (10 * i + (c - 48))
               else Some (i, s)
  end.

(** states[BARE][t-'A'] restricted to the supported conversion characters *)
Definition conv_type (t : Z) : option Z :=
  if t =? 115 then Some T_PTR                                              (* s *)
  else if (t =? 100) || (t =? 105) then Some T_INT                         (* d i *)
  else if (t =? 117) || (t =? 120) || (t =? 88) then Some T_UINT           (* u x X *)
  else if (t =? 101) || (t =? 102) || (t =? 103) || (t =? 69) || (t =? 70) || (t =? 71)
  then Some T_DBL                                                          (* e f g E F G  (a/A: unmodelled) *)
  else None.
(** states[LPRE][t-'A'] restricted to the supported conversion characters (after one 'l') *)
Definition conv_type_l (t : Z) : option Z :=
  if (t =? 100) || (t =? 105) then Some T_LONG                              (* ld li *)
  else if (t =? 117) || (t =? 120) || (t =? 88) then Some T_ULONG          (* lu lx lX *)
  else None.
(** states[LLPRE][t-'A'] restricted to the supported conversion characters (after "ll") *)
Definition conv_type_ll (t : Z) : option Z :=
  if (t =? 100) || (t =? 105) then Some T_LLONG                             (* lld lli *)
  else if (t =? 117) || (t =? 120) || (t =? 88) then Some T_ULLONG         (* llu llx llX *)
  else None.
(** the type-specifier suffix of a directive: (pop_arg type, the parser state [ps] before the
    conversion character, number of format bytes consumed) — printf_core's [st]/[ps] loop *)
Definition conv_state (s : list Z) : option (Z * Z * nat) :=
  match s with
  | [] => None
  | t :: s' =>
      if t =? 108 then                                                     (* 'l' *)
        match s' with
        | [] => None
        | t2 :: s'' =>
            if t2 =? 108 then                                              (* "ll" *)
              match s'' with
              | [] => None
              | t3 :: _ => let? ty := conv_type_ll t3 in Some (ty, LLPRE, 3%nat)
              end
            else let? ty := conv_type_l t2 in Some (ty, LPRE, 2%nat)
        end
      else let? ty := conv_type t in Some (ty, BARE, 1%nat)
  end.

Record dir : Type := mkDir { d_fl : Z; d_w : Z; d_p : Z; d_xp : bool; d_t : Z; d_ty : Z }.
(** the parser state before the conversion char ([ps]) and the suffix length, from the pop type *)
Definition dir_ps (d : dir) : Z :=
  if (d_ty d =? T_LONG) || (d_ty d =? T_ULONG) then LPRE
  else if (d_ty d =? T_LLONG) || (d_ty d =? T_ULLONG) then LLPRE else BARE.
Definition dir_len (d : dir) : nat :=
  if (d_ty d =? T_LONG) || (d_ty d =? T_ULONG) then 2%nat
  else if (d_ty d =? T_LLONG) || (d_ty d =? T_ULLONG) then 3%nat else 1%nat.

(** [s]: the bytes after the '%'.  Returns the directive and the rest of the format.
    (Boolean tests rather than literal patterns: friendlier to the walk proofs.) *)
Definition parse_dir (s : list Z) : option (dir * list Z) :=
  let positional := match s with
                    | c1 :: c2 :: _ => is_digit c1 && (c2 =? 36)
                    | [c1] => is_digit c1          (* (no directive is that short anyway) *)
                    | [] => false
                    end in
  if positional then None else
  let '(fl, s1) := parse_flags s 0 in
  match s1 with
  | [] => None
  | c1 :: _ =>
    if c1 =? 42 then None else                                             (* '*' width *)
    let? (w, s2) := getint s1 0 in
    match s2 with
    | [] => None
    | c2 :: s2' =>
      let pxs : option (Z * bool * list Z) :=
        if c2 =? 46 then                                                   (* '.' precision *)
          match s2' with
          | [] => None
          | c3 :: _ => if c3 =? 42 then None                               (* ".*" *)
                       else let? (p, s3) := getint s2' 0 in Some (p, true, s3)
          end
        else Some (-1, false, s2) in
      match pxs with
      | None => None
      | Some (p, xp, s3) =>
        let? (ty, ps, n) := conv_state s3 in
        Some (mkDir fl w p xp (nth (n - 1)%nat s3 0) ty, skipn n s3)
      end
    end
  end.

(* ================================================================= *)
(** ** The conversions *)
(* ================================================================= *)

Section PrintfModel.
  Context {St : Type}.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.

  (** printf_core's INLINED pad(): nothing, or one out() of w-l copies of c
      (256 or more bytes would loop over a 256-byte chunk: unmodelled) *)
  Definition mpad (c w l fl : Z) : M St unit :=
    if negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l) then mret tt
    else if 256 <=? w - l then munr
    else OUT (zrepeat c (w - l)).

  (** the common tail of the integer and string conversions (a..z = [body]):
<<
    if (p < z-a) p = z-a;   if (p > INT_MAX-pl) goto overflow;
    if (w < pl+p) w = pl+p; if (w > INT_MAX-cnt) goto overflow;
    pad(f, ' ', w, pl+p, fl); out(f, prefix, pl); pad(f, '0', w, pl+p, fl^ZERO_PAD);
    pad(f, '0', p, z-a, 0); out(f, a, z-a); pad(f, ' ', w, pl+p, fl^LEFT_ADJ);
    l = w;   (then at the loop head: cnt += l)
>> returns the new cnt *)
  Definition conv_tail (cnt fl w p : Z) (prefix body : list Z) : M St Z :=
    let pl := zlength prefix in
    let n := zlength body in
    let p := Z.max p n in
    if INT_MAX - pl <? p then munr else
    let w := Z.max w (pl + p) in
    if INT_MAX - cnt <? w then munr else
    mpad 32 w (pl + p) fl ;;;
    OUT prefix ;;;
    mpad 48 w (pl + p) (Z.lxor fl ZERO_PAD) ;;;
    mpad 48 p n 0 ;;;
    OUT body ;;;
    mpad 32 w (pl + p) (Z.lxor fl LEFT_ADJ) ;;;
    mret (cnt + w).

  (** d i u x X after fmt_u/fmt_x: [argi] the uintmax_t value, [body] its digits
<<
    if (xp && p<0) goto overflow;  if (xp) fl &= ~ZERO_PAD;
    if (!arg.i && !p) { a=z; break; }   p = MAX(p, z-a + !arg.i);  break;
>> *)
  Definition conv_int (cnt fl w p : Z) (xp : bool) (argi : Z) (prefix body : list Z) : M St Z :=
    if xp && (p <? 0) then munr else
    let fl := if xp then Z.land fl (Z.lnot ZERO_PAD) else fl in
    if (argi =? 0) && (p =? 0) then conv_tail cnt fl w p prefix []
    else conv_tail cnt fl w (Z.max p (zlength body + (if argi =? 0 then 1 else 0))) prefix body.

  (** one directive with its argument; [fl] already has ZERO_PAD cleared when
      LEFT_ADJ is set ("- and 0 flags are mutually exclusive") *)
  Definition conv (cnt : Z) (d : dir) (a : parg) : M St Z :=
    let fl := if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD) in
    let w := d_w d in let p := d_p d in let xp := d_xp d in let t := d_t d in
    match a with
    | PA_s s =>                                                             (* %s *)
        if negb (d_ty d =? T_PTR) then munr else
        (* z = a + strnlen(a, p<0 ? INT_MAX : p); if (p<0 && *z) goto overflow; p = z-a; fl &= ~ZERO_PAD *)
        if (p <? 0) && (INT_MAX <=? zlength s) then munr else
        let n := if p <? 0 then zlength s else Z.min (zlength s) p in
        conv_tail cnt (Z.land fl (Z.lnot ZERO_PAD)) w n [] (firstn (Z.to_nat n) s)
    | PA_i i =>                                                             (* %d %i *)
        if negb (d_ty d =? T_INT) then munr else
        let argi := i mod 2^64 in                                           (* arg.i = (uintmax_t)(int) *)
        (* pl=1; if (arg.i>INTMAX_MAX) arg.i=-arg.i; else if (fl&MARK_POS) prefix++; else if (fl&PAD_POS) prefix+=2; else pl=0; *)
        let '(argi, prefix) :=
          if INTMAX_MAX <? argi then ((- argi) mod 2^64, [45])
          else if negb (Z.land fl MARK_POS =? 0) then (argi, [43])
          else if negb (Z.land fl PAD_POS =? 0) then (argi, [32])
          else (argi, []) in
        conv_int cnt fl w p xp argi prefix (dec_digits argi)
    | PA_u u =>                                                             (* %u %x %X *)
        if negb (d_ty d =? T_UINT) then munr else
        if t =? 117 then conv_int cnt fl w p xp u [] (dec_digits u)
        else
          (* a = fmt_x(arg.i, z, t&32); if (arg.i && (fl & ALT_FORM)) prefix+=(t>>4), pl=2; *)
          let prefix := if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0)
                        then (if t =? 120 then [48; 120] else [48; 88]) else [] in
          conv_int cnt fl w p xp u prefix (hex_digits (Z.land t 32) u)
    | PA_li i =>                                                            (* %ld %li %lld %lli *)
        if negb ((d_ty d =? T_LONG) || (d_ty d =? T_LLONG)) then munr else
        if negb ((t =? 100) || (t =? 105)) then munr else
        let argi := i mod 2^64 in                                           (* arg.i = (uintmax_t)(long) *)
        let '(argi, prefix) :=
          if INTMAX_MAX <? argi then ((- argi) mod 2^64, [45])
          else if negb (Z.land fl MARK_POS =? 0) then (argi, [43])
          else if negb (Z.land fl PAD_POS =? 0) then (argi, [32])
          else (argi, []) in
        conv_int cnt fl w p xp argi prefix (dec_digits argi)
    | PA_lu u =>                                                            (* %lu %lx %lX %llu %llx %llX *)
        if negb ((d_ty d =? T_ULONG) || (d_ty d =? T_ULLONG)) then munr else
        if t =? 117 then conv_int cnt fl w p xp u [] (dec_digits u)
        else if negb ((t =? 120) || (t =? 88)) then munr else
          let prefix := if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0)
                        then (if t =? 120 then [48; 120] else [48; 88]) else [] in
          conv_int cnt fl w p xp u prefix (hex_digits (Z.land t 32) u)
    | PA_g dd =>                                                            (* %e %f %g %E %F %G *)
        if negb (d_ty d =? T_DBL) then munr else
        if xp && (p <? 0) then munr else
        if (1 <? w) || (2^20 <=? p) then munr else                          (* Ref/F_fmt_fp.v's envelope *)
        r <- OUTFP (f128_of_d dd) w p fl t ;;
        if (r <? 0) || (INT_MAX - cnt <? r) then munr else mret (cnt + r)
    end.

  (** the main loop, from its head with [cnt] chars counted so far and the
      format's remaining bytes [s] (a C string: it ends at its first NUL) *)
  Fixpoint printf_loop (fuel : nat) (s : list Z) (args : list parg) (cnt : Z) {struct fuel} : M St Z :=
    match fuel with
    | O => munr
    | S fuel' =>
      match s with
      | [] => munr                                   (* no NUL terminator within [s] *)
      | c :: _ =>
        if c =? 0 then mret cnt else
        let lit := lit_run s in
        let l := zlength lit in
        let s1 := skipn (Datatypes.length lit) s in  (* starts with the NUL or the '%' that stopped the run *)
        match s1 with
        | [] => munr                                 (* no NUL terminator within [s] *)
        | c1 :: s2 =>
          if (c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end
          then munr                                  (* "%%" (would extend the literal run) / nothing after '%' *)
          else if 0 <? l then
            (if INT_MAX - cnt <? l then munr
             else OUT lit ;;; printf_loop fuel' s1 args (cnt + l))
          else                                       (* l = 0: c = c1 = '%' *)
            match parse_dir s2, args with
            | Some (d, s3), a :: args' =>
                OUT [] ;;;
                cnt' <- conv cnt d a ;;
                printf_loop fuel' s3 args' cnt'
            | _, _ => munr
            end
        end
      end
    end.

  Definition printf_model (fmt : list Z) (args : list parg) : M St Z :=
    printf_loop (Datatypes.length fmt) fmt args 0.
End PrintfModel.

Arguments mpad {St} OUT _ _ _ _.
Arguments conv_tail {St} OUT _ _ _ _ _ _.
Arguments conv_int {St} OUT _ _ _ _ _ _ _ _.
Arguments conv {St} OUT OUTFP _ _ _.
Arguments printf_loop {St} OUT OUTFP _ _ _ _.
Arguments printf_model {St} OUT OUTFP _ _.

(* ================================================================= *)
(** ** The fmt_fp calls a run performs (for the per-call machine hypotheses) *)
(* ================================================================= *)
(** (y, w, p, fl, t) of every floating conversion of [fmt] against [args], in
    order (over-approximated: collected as if no unmodelled path were taken). *)
Fixpoint fp_calls (fuel : nat) (s : list Z) (args : list parg) {struct fuel} : list (Z * Z * Z * Z * Z) :=
  match fuel with
  | O => []
  | S fuel' =>
    match s with
    | [] => []
    | c :: _ =>
      if c =? 0 then [] else
      let lit := lit_run s in
      let s1 := skipn (Datatypes.length lit) s in
      if 0 <? zlength lit then fp_calls fuel' s1 args
      else match s1 with
           | _ :: s2 =>
             match parse_dir s2, args with
             | Some (d, s3), a :: args' =>
                 match a with
                 | PA_g dd =>
                     let fl := if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD) in
                     (f128_of_d dd, d_w d, d_p d, fl, d_t d) :: fp_calls fuel' s3 args'
                 | _ => fp_calls fuel' s3 args'
                 end
             | _, _ => []
             end
           | _ => []
           end
    end
  end.

(** the first, validating pass [printf_core(0, fmt, ..)] returns 0 (and touches
    nothing) iff the format is a literal run followed by its NUL or by a
    (non-positional) directive we model *)
Definition pass1_ok (fmt : list Z) : bool :=
  let lit := lit_run fmt in
  (zlength lit <=? INT_MAX) &&
  match skipn (Datatypes.length lit) fmt with
  | [] => false
  | c1 :: s2 =>
      if c1 =? 0 then true
      else match s2 with
           | [] => false
           | c2 :: _ => negb (c2 =? 37) && match parse_dir s2 with Some _ => true | None => false end
           end
  end.

(* ================================================================= *)
(** ** The piece lists (sink-independent) of floating-free runs *)
(* ================================================================= *)
(** For a run without floating conversions the model is "OUT each piece, return
    the count": [printf_pieces] computes the pieces ([None] = an unmodelled path). *)
Definition pad_pieces (c w l fl : Z) : option (list (list Z)) :=
  if negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l) then Some []
  else if 256 <=? w - l then None
  else Some [zrepeat c (w - l)].

Definition tail_pieces (cnt fl w p : Z) (prefix body : list Z) : option (list (list Z) * Z) :=
  let pl := zlength prefix in
  let n := zlength body in
  let p := Z.max p n in
  if INT_MAX - pl <? p then None else
  let w := Z.max w (pl + p) in
  if INT_MAX - cnt <? w then None else
  let? p1 := pad_pieces 32 w (pl + p) fl in
  let? p2 := pad_pieces 48 w (pl + p) (Z.lxor fl ZERO_PAD) in
  let? p3 := pad_pieces 48 p n 0 in
  let? p4 := pad_pieces 32 w (pl + p) (Z.lxor fl LEFT_ADJ) in
  Some (p1 ++ [prefix] ++ p2 ++ p3 ++ [body] ++ p4, cnt + w).

Definition int_pieces (cnt fl w p : Z) (xp : bool) (argi : Z) (prefix body : list Z) : option (list (list Z) * Z) :=
  if xp && (p <? 0) then None else
  let fl := if xp then Z.land fl (Z.lnot ZERO_PAD) else fl in
  if (argi =? 0) && (p =? 0) then tail_pieces cnt fl w p prefix []
  else tail_pieces cnt fl w (Z.max p (zlength body + (if argi =? 0 then 1 else 0))) prefix body.

Definition conv_pieces (cnt : Z) (d : dir) (a : parg) : option (list (list Z) * Z) :=
  let fl := if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD) in
  let w := d_w d in let p := d_p d in let xp := d_xp d in let t := d_t d in
  match a with
  | PA_s s =>
      if negb (d_ty d =? T_PTR) then None else
      if (p <? 0) && (INT_MAX <=? zlength s) then None else
      let n := if p <? 0 then zlength s else Z.min (zlength s) p in
      tail_pieces cnt (Z.land fl (Z.lnot ZERO_PAD)) w n [] (firstn (Z.to_nat n) s)
  | PA_i i =>
      if negb (d_ty d =? T_INT) then None else
      let argi := i mod 2^64 in
      let '(argi, prefix) :=
        if INTMAX_MAX <? argi then ((- argi) mod 2^64, [45])
        else if negb (Z.land fl MARK_POS =? 0) then (argi, [43])
        else if negb (Z.land fl PAD_POS =? 0) then (argi, [32])
        else (argi, []) in
      int_pieces cnt fl w p xp argi prefix (dec_digits argi)
  | PA_u u =>
      if negb (d_ty d =? T_UINT) then None else
      if t =? 117 then int_pieces cnt fl w p xp u [] (dec_digits u)
      else
        let prefix := if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0)
                      then (if t =? 120 then [48; 120] else [48; 88]) else [] in
        int_pieces cnt fl w p xp u prefix (hex_digits (Z.land t 32) u)
  | PA_li i =>
      if negb ((d_ty d =? T_LONG) || (d_ty d =? T_LLONG)) then None else
      if negb ((t =? 100) || (t =? 105)) then None else
      let argi := i mod 2^64 in
      let '(argi, prefix) :=
        if INTMAX_MAX <? argi then ((- argi) mod 2^64, [45])
        else if negb (Z.land fl MARK_POS =? 0) then (argi, [43])
        else if negb (Z.land fl PAD_POS =? 0) then (argi, [32])
        else (argi, []) in
      int_pieces cnt fl w p xp argi prefix (dec_digits argi)
  | PA_lu u =>
      if negb ((d_ty d =? T_ULONG) || (d_ty d =? T_ULLONG)) then None else
      if t =? 117 then int_pieces cnt fl w p xp u [] (dec_digits u)
      else if negb ((t =? 120) || (t =? 88)) then None else
        let prefix := if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0)
                      then (if t =? 120 then [48; 120] else [48; 88]) else [] in
        int_pieces cnt fl w p xp u prefix (hex_digits (Z.land t 32) u)
  | PA_g _ => None
  end.

Fixpoint printf_pieces_loop (fuel : nat) (s : list Z) (args : list parg) (cnt : Z) {struct fuel}
    : option (list (list Z) * Z) :=
  match fuel with
  | O => None
  | S fuel' =>
    match s with
    | [] => None
    | c :: _ =>
      if c =? 0 then Some ([], cnt) else
      let lit := lit_run s in
      let l := zlength lit in
      let s1 := skipn (Datatypes.length lit) s in
      match s1 with
      | [] => None
      | c1 :: s2 =>
        if (c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end then None
        else if 0 <? l then
          (if INT_MAX - cnt <? l then None
           else let? (ps, r) := printf_pieces_loop fuel' s1 args (cnt + l) in Some (lit :: ps, r))
        else
          match parse_dir s2, args with
          | Some (d, s3), a :: args' =>
              let? (ps1, cnt') := conv_pieces cnt d a in
              let? (ps, r) := printf_pieces_loop fuel' s3 args' cnt' in
              Some ([] :: ps1 ++ ps, r)
          | _, _ => None
          end
      end
    end
  end.

Definition printf_pieces (fmt : list Z) (args : list parg) : option (list (list Z) * Z) :=
  printf_pieces_loop (Datatypes.length fmt) fmt args 0.

(** The DSL images' format strings and their addresses: Common/PrintfL/Printf_fmts.v. *)
