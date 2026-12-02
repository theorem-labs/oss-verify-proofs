(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bignum/proofs/lib/Spec/PrintfModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 123 of its 220 lines of code are new or changed and 246 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3 Require Import GzPrintf.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Module P1A.
Notation "'let?' x ':=' e 'in' k" :=
  (match e with Some x => k | None => None end)
  (at level 200, x pattern, e at level 100, k at level 200, only parsing).

Definition zlength {A} (l : list A) : Z := Z.of_nat (length l).
Definition INT_MAX : Z := 2147483647.
Definition is_digit (c : Z) : bool := (48 <=? c) && (c <=? 57).
Definition T_PTR : Z := 9.  Definition T_INT : Z := 10.  Definition T_UINT : Z := 11.  Definition T_SIZET : Z := 20.  Definition T_DBL : Z := 25.
Definition ZTPRE : Z := 6.
Definition T_LLONG : Z := 19.  Definition LPRE : Z := 1.  Definition LLPRE : Z := 2.
Definition FLAGMASK : Z := 75913.

Fixpoint lit_run (s : list Z) : list Z :=
  match s with
  | [] => []
  | c :: s' => if (c =? 0) || (c =? 37) then [] else c :: lit_run s'
  end.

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

Fixpoint getint (s : list Z) (i : Z) {struct s} : option (Z * list Z) :=
  match s with
  | [] => Some (i, s)
  | c :: s' => if is_digit c then
                 if (214748364 <? i) || (INT_MAX - 10 * i <? c - 48) then None
                 else getint s' (10 * i + (c - 48))
               else Some (i, s)
  end.

Definition conv_type (t : Z) : option Z :=
  if t =? 115 then Some T_PTR
  else if (t =? 100) || (t =? 105) then Some T_INT
  else if (t =? 117) || (t =? 120) || (t =? 88) then Some T_UINT
  else if t =? 99 then Some T_INT
  else if (t =? 101) || (t =? 102) || (t =? 103) || (t =? 69) || (t =? 70) || (t =? 71)
  then Some T_DBL
  else None.
Definition conv_type_z (t : Z) : option Z :=
  if t =? 117 then Some T_SIZET else None.
Definition conv_type_ll (t : Z) : option Z :=
  if (t =? 100) || (t =? 105) then Some T_LLONG else None.
Definition conv_state (s : list Z) : option (Z * Z * nat) :=
  match s with
  | [] => None
  | t :: s' =>
      if t =? 122 then
        match s' with
        | [] => None
        | t2 :: _ => let? ty := conv_type_z t2 in Some (ty, ZTPRE, 2%nat)
        end
      else if t =? 108 then
        match s' with
        | t2 :: t3 :: _ => if t2 =? 108 then let? ty := conv_type_ll t3 in Some (ty, LLPRE, 3%nat) else None
        | _ => None
        end
      else let? ty := conv_type t in Some (ty, 0, 1%nat)
  end.

Record dir : Type := mkDir { d_fl : Z; d_w : Z; d_p : Z; d_xp : bool; d_t : Z; d_ty : Z }.

Definition parse_dir (s : list Z) : option (dir * list Z) :=
  let positional := match s with
                    | c1 :: c2 :: _ => is_digit c1 && (c2 =? 36)
                    | [c1] => is_digit c1
                    | [] => false
                    end in
  if positional then None else
  let '(fl, s1) := parse_flags s 0 in
  match s1 with
  | [] => None
  | c1 :: _ =>
    if c1 =? 42 then None else
    let? (w, s2) := getint s1 0 in
    match s2 with
    | [] => None
    | c2 :: s2' =>
      let pxs : option (Z * bool * list Z) :=
        if c2 =? 46 then
          match s2' with
          | [] => None
          | c3 :: _ => if c3 =? 42 then None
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
End P1A.

Definition fmt_atA (segs : list Segment) (Fm : Z) (fmt : list Z) : Prop :=
  ro_bytes segs Fm (gz_bytes (fmt ++ [0])) /\ Forall (fun c => 0 < c < 256) fmt
  /\ FMT_LO <= Fm /\ Fm + zlen fmt + 1 <= FMT_HI /\ P1A.pass1_ok (fmt ++ [0]) = true.

Definition fmt_inA (segs : list Segment) (m : mem) (Fm VA : Z) (fmt : list Z) : Prop :=
  fmt_atA segs Fm fmt
  \/ (bytes_at segs m Fm (gz_bytes (fmt ++ [0])) /\ Forall (fun c => 0 < c < 256) fmt
      /\ FMT_LO <= Fm /\ VA <= Fm /\ Fm + zlen fmt + 1 <= 2 ^ 63 /\ P1A.pass1_ok (fmt ++ [0]) = true).

(** "%s" (gz_open) and "%s%s%s" (gz_error), as [fmt_s] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzOpenP.v and [fmt_sss] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzLibP.v. *)
Definition fmt_sA : list Z := [37; 115].
Definition fmt_sssA : list Z := [37; 115; 37; 115; 37; 115].

(** The vsnprintf interceptor's trampoline in gzio's ASan link (gzvprintf's call target). *)
Definition VSNPRINTF_PCA : Z := 0x473c0.

(** The strings of a va_list's arguments: each one's bytes and NUL, the range printf_common checks for its %s. *)
Fixpoint str_bufs (slots : list word) (args : list gz_arg) {struct args} : list (Z * Z) :=
  match args, slots with
  | GaStr s :: args', w :: slots' => (bv_unsigned w, zlen s + 1) :: str_bufs slots' args'
  | _ :: args', _ :: slots' => str_bufs slots' args'
  | _, _ => []
  end.

Definition vsn_shapeA (fmt : list Z) (args : list gz_arg) : Prop :=
  ((fmt = [37; 100] \/ fmt = [37; 99]) /\ exists v, args = [GaInt v])
  \/ (fmt = [37; 102] /\ exists (md : rmode) (a : Z), args = [GaDouble (fst (fp_convert fmt_single fmt_double md a))])
  \/ (fmt = [37; 115] /\ exists s, args = [GaStr s])
  \/ (Forall (fun c => c <> 37) fmt /\ args = []).

(** Where they lie: a format with an argument is static (the harness's literals), the va area is in the user stack,
    and a "%s" string lies at or above the va area (in a caller's frame: REAL vsnprintf may run its vfprintf
    interceptor at any stack pointer up to the va area). *)
Definition vsn_placeA (Fm VA : Z) (fmt : list Z) (slots : list word) (args : list gz_arg) : Prop :=
  (args <> [] -> Fm + zlen fmt + 1 <= FMT_HI)
  /\ VA + 8 * zlen slots <= USTACK_TOP
  /\ (forall s w ws, args = [GaStr s] -> slots = w :: ws -> VA <= bv_unsigned w).

Section IcptSnA.
Context {St ptr DS IS Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
(** The client's own live chunks and fake frames (GzContractsB's kit (c)). *)
Variable cl_live : Cl -> list (Z * Z).
Variable cl_frames : Cl -> list (Z * nat).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
(** The callees' entries on the ASan image and their stack budgets. *)
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
(** The gz model's effects (its [gvsnprintf]) and vsnprintf's stack budget on the ASan image. *)
Variable gops : gz_ops (@M St) ptr DS IS.
Variable vsn_stkA : Z.

Local Notation call_contract_A := (GzContractsB.call_contract_A addr env frame cl_live cl_frames RT nstep).

(** [str_home] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzLibP.v at the ASan image: inside an allocation the gz layer owns (its NUL too), in read-only
    memory, or in the caller's frame, at or above the callee's [sp]. *)
Definition str_homeA (sp : word) (O : list (ptr * Z)) (P : Z) (bs : list Z) : Prop :=
  (exists p n, In (p, n) O /\ addr p = P /\ zlen bs + 1 <= n) \/ ro_bytes bsegs P (gz_bytes (bs ++ [0]))
  \/ bv_unsigned sp <= P.

(** [str_slack] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzLibP.v at the ASan image: the readable tail of the aligned word holding the NUL. *)
Definition str_slackA (m : mem) (P : Z) (bs : list Z) : Prop :=
  exists slack : list byte, bytes_at bsegs m (P + zlen bs + 1) slack /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length slack).

(** snprintf(q, n, "%s", s1) into the owned block [q] of [n] bytes, with room; the text at most 80 bytes. *)
Definition snprintf1_cspecA : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n Fm P1 : Z) (bs1 : list Z),
  zlen bs1 <= 80 -> zlen bs1 + 1 <= n -> n < 2 ^ 31 ->
  call_contract_A (cpc_of CSnprintf) (cstack_of CSnprintf) 0 0 0 (O1 ++ (q, n) :: O2)
    (mret (zlen bs1)) [] (fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m sp a0 a1 a2 a3 _ _ _ _ =>
       a0 = wz (addr q) /\ a1 = wz n /\ 0 < addr q /\ addr q + n < 2 ^ 63
       /\ ro_bytes bsegs Fm (gz_bytes (fmt_sA ++ [0])) /\ a2 = wz Fm
       /\ cstr bsegs m P1 bs1 /\ str_homeA sp (O1 ++ O2) P1 bs1 /\ str_slackA m P1 bs1 /\ a3 = wz P1)
    (fun _ _ _ _ => [(addr q, n); (Fm, zlen fmt_sA + 1); (P1, zlen bs1 + 1)])
    (fun r _ m' a0' => a0' = wz r /\ u8arr bsegs m' (addr q) (gz_bytes (bs1 ++ [0]))).

(** [snprintf1_cspecA] with the string in a fake frame of the client: word for word, except that [str_homeA] becomes
    the frame place GzOpenBW's [gzopen_stmtAW] gives the path. *)
Definition snprintf1_cspecAF : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n Fm P1 fP : Z) (kP : nat) (bs1 : list Z),
  zlen bs1 <= 80 -> zlen bs1 + 1 <= n -> n < 2 ^ 31 ->
  call_contract_A (cpc_of CSnprintf) (cstack_of CSnprintf) 0 0 0 (O1 ++ (q, n) :: O2)
    (mret (zlen bs1)) [] (fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun c _ m sp a0 a1 a2 a3 _ _ _ _ =>
       a0 = wz (addr q) /\ a1 = wz n /\ 0 < addr q /\ addr q + n < 2 ^ 63
       /\ ro_bytes bsegs Fm (gz_bytes (fmt_sA ++ [0])) /\ a2 = wz Fm
       /\ cstr bsegs m P1 bs1 /\ In (fP, kP) (cl_frames c) /\ fP <= P1 /\ P1 + zlen bs1 + 1 <= fP + fs_size kP - 8
       /\ str_slackA m P1 bs1 /\ a3 = wz P1)
    (fun _ _ _ _ => [(addr q, n); (Fm, zlen fmt_sA + 1); (P1, zlen bs1 + 1)])
    (fun r _ m' a0' => a0' = wz r /\ u8arr bsegs m' (addr q) (gz_bytes (bs1 ++ [0]))).

(** snprintf(q, n, "%s%s%s", s1, s2, s3) into the owned block [q] of [n] bytes, with room for all of it; the text at
    most 80 bytes. *)
Definition snprintf3_cspecA : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n Fm P1 P2 P3 : Z) (bs1 bs2 bs3 : list Z),
  zlen bs1 + zlen bs2 + zlen bs3 <= 80 -> zlen bs1 + zlen bs2 + zlen bs3 + 1 <= n -> n < 2 ^ 31 ->
  call_contract_A (cpc_of CSnprintf) (cstack_of CSnprintf) 0 0 0 (O1 ++ (q, n) :: O2)
    (mret (zlen bs1 + zlen bs2 + zlen bs3)) [] (fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m sp a0 a1 a2 a3 a4 a5 _ _ =>
       a0 = wz (addr q) /\ a1 = wz n /\ 0 < addr q /\ addr q + n < 2 ^ 63
       /\ ro_bytes bsegs Fm (gz_bytes (fmt_sssA ++ [0])) /\ a2 = wz Fm
       /\ cstr bsegs m P1 bs1 /\ str_homeA sp (O1 ++ O2) P1 bs1 /\ str_slackA m P1 bs1 /\ a3 = wz P1
       /\ cstr bsegs m P2 bs2 /\ str_homeA sp (O1 ++ O2) P2 bs2 /\ str_slackA m P2 bs2 /\ a4 = wz P2
       /\ cstr bsegs m P3 bs3 /\ str_homeA sp (O1 ++ O2) P3 bs3 /\ str_slackA m P3 bs3 /\ a5 = wz P3)
    (fun _ _ _ _ => [(addr q, n); (Fm, zlen fmt_sssA + 1); (P1, zlen bs1 + 1); (P2, zlen bs2 + 1); (P3, zlen bs3 + 1)])
    (fun r _ m' a0' => a0' = wz r /\ u8arr bsegs m' (addr q) (gz_bytes (bs1 ++ bs2 ++ bs3 ++ [0]))).

(** vsnprintf(D, n, fmt, va), n >= 1, into [n] bytes inside one block the gz layer owns (GzPrintf's [vsn_call]): the
    text's first [min(|text|, n-1)] bytes, then a NUL; the rest of the [n] bytes kept; the text's length in a0.  On
    the ASan image it is stated for the harness's five calls ([vsn_shapeA], [vsn_placeA]), and the kept ranges [Kx]
    lie in blocks the gz layer owns (as gzvprintf's do: the state, its buffers, the rest of [in]). *)
Definition vsn_callA : Prop :=
  forall (O : list (ptr * Z)) (D n Fm VA : Z) (bs fmt : list Z) (slots : list word) (args : list gz_arg)
         (out : list Z) (Kx : list (Z * Z)),
  1 <= n < 2 ^ 31 -> zlen bs = n -> gvsnprintf gops fmt args = Some out -> zlen out <= SN_TEXT_MAX ->
  vsn_shapeA fmt args -> vsn_placeA Fm VA fmt slots args ->
  (exists p k, In (p, k) O /\ addr p <= D /\ D + n <= addr p + k) ->
  disj_all [(D, D + n)] Kx ->
  Forall (fun iv => exists p k, In (p, k) O /\ addr p <= fst iv /\ snd iv <= addr p + k) Kx ->
  call_contract_A VSNPRINTF_PCA vsn_stkA 0 0 0 O (gret gops out) [] Kx (fun _ => O)
    (fun _ _ m sp a0 a1 a2 a3 _ _ _ _ =>
       u8arr bsegs m D (gz_bytes bs) /\ a0 = wz D /\ a1 = wz n
       /\ fmt_inA bsegs m Fm VA fmt /\ a2 = wz Fm /\ a3 = wz VA /\ vargs bsegs m (bv_unsigned sp) VA slots args)
    (fun _ _ _ _ => (D, n) :: (Fm, zlen fmt + 1) :: str_bufs slots args)
    (fun r _ m' a0' =>
       a0' = gzw (zlen r)
       /\ u8arr bsegs m' D (gz_bytes (lput bs 0 (firstn (Z.to_nat (Z.min (zlen r) (n - 1))) r ++ [0])))).

(** ICPT_SN: the three contracts together ([icpt_sn_A] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v is it at the model of each ceiling;
    the instance proves it). *)
Definition icpt_snA : Prop := snprintf1_cspecA /\ snprintf3_cspecA /\ vsn_callA.

End IcptSnA.
