(* HEAD model lemmas and NEEDBITS loop for the 1.4 UBSan image. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.

Module InflA_Head1.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.CatExec OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.CatSim OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.SeqExec OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.StoreOk OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Hoare OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.StepTac.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1.SymEx2Expr OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1.SymEx2 OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1.SymEx2Tac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1.MemRel OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1.SymAux OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1.RomRead.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateInvKit OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU.Segs6u.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S.ISLayout OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S.InflMem.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.IS6 OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflRod6 OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflCtx6 OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflArmLib6 OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflArmLib6b OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflNeed6.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac symex_read_hook ::= p4c_hook.   (* P4c (pc-inflate U5): the cells4 read branch (InflArmLib6) *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition hx (hd : Z) : Z := hd mod 2 ^ 8 * 2 ^ 8 + hd / 2 ^ 8.

(* [comment removed for export] *)
Definition head_B (w1 : iw) : ares unit :=
  let s := w_s w1 in let c := w_c w1 in let r := w_r w1 in
  let hd := ir_hold r in
  let hd2 := hd / 2 ^ 4 in
  let len := hd2 mod 2 ^ 4 + 8 in
  let r2 := irset_bits (irset_hold r hd2) (ir_bits r - 4) in
  if negb (hx hd mod 31 =? 0) then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r)
  else if negb (hd mod 2 ^ 4 =? 8) then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_unknown_compression_method) r)
  (* pc-inflate U5 (c), 2026-11-04: zlib 1.3.1's header check (minigzip-ubsan; model: arm_HEAD at ivar_ref), the text
     of the plain twin J6P/InflA_Head3ap (       , HNE-2 plain P4 (b)): len is stored into wbits first when wbits = 0,
     then the size is checked against the stored wbits. Replaces set-16's order (check first). *)
  else
    if (15 <? len) || (negb (is_wbits s =? 0) && (is_wbits s <? len)) then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_window_size) r2)
    else
      let s1 := if is_wbits s =? 0 then iset_wbits s len else s in
      ARun tt (mkW (iset_mode (iset_check (iset_flags (iset_dmax s1 (2 ^ len)) 0) 1) (if negb (Z.land hd2 512 =? 0) then DICTID else TYPE))
                      (icset_adler c 1) (irset_bits (irset_hold r2 0) 0)).

Lemma BITSv_mod : forall h n, 0 <= h -> 0 <= n <= 32 -> BITSv h n = h mod 2 ^ n.
Proof. intros h n Hh Hn. rewrite BITSv_land, Z.land_ones by lia. reflexivity. Qed.

Lemma hx_eq : forall hd, 0 <= hd < 2 ^ 64 -> wrap64 (shl32 (BITSv hd 8) 8 + Z.shiftr hd 8) = hx hd.
Proof.
  intros hd Hhd. unfold hx. rewrite BITSv_mod by lia.
  assert (H8 : 0 <= hd mod 2 ^ 8 < 2 ^ 8) by (apply Z.mod_pos_bound; lia).
  assert (Hq : 0 <= hd / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold shl32. rewrite Z.shiftl_mul_pow2 by lia. rewrite wrap32_id by lia. rewrite Z.shiftr_div_pow2 by lia.
  apply wrap64_id. lia.
Qed.

Lemma arm_HEAD_run : forall s c r s1 c1 r1,
  (is_wrap s = 1 \/ is_wrap s = 3 \/ is_wrap s = 5 \/ is_wrap s = 7) -> (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->   (* E12 (      ): + wraps 3 / 7, no gzip header *)
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s1 c1 r1) -> s1 = s ->
  4 <= ir_bits r1 < 64 -> 0 <= ir_hold r1 < 2 ^ ir_bits r1 ->
  arm_HEAD ivar_ref (mkW s c r) = head_B (mkW s1 c1 r1).
Proof.
  intros s c r s1 c1 r1 Hw Hng HN -> Hb Hh.
  assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64) by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
  assert (Hq4 : 0 <= ir_hold r1 / 2 ^ 4 < 2 ^ 60) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (Hm4 : 0 <= (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 < 16) by (apply Z.mod_pos_bound; lia).
  unfold arm_HEAD. mstep1 (@gs_eq inflate_state). replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia).
  rewrite abind_run, HN. mstep1 HOLD_eq.
  replace (negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r1 =? 35615)) with false
    by (clear - Hng; destruct Hng as [E|E]; [rewrite E; reflexivity | rewrite (proj2 (Z.eqb_neq _ _) E), andb_false_r; reflexivity]).
  replace (Z.land (is_wrap s) 1 =? 0) with false by (clear - Hw; destruct Hw as [-> | [-> | [-> | ->]]]; reflexivity). cbn [negb andb orb].
  mstep1 BITS_eq. rewrite hx_eq by exact Hh64.
  unfold head_B. cbn [w_s w_c w_r].
  destruct (hx (ir_hold r1) mod 31 =? 0); cbn [negb]; [| rewrite go_bad_eq; reflexivity].
  mstep1 BITS_eq. rewrite (BITSv_mod (ir_hold r1) 4) by lia. unfold Z_DEFLATED.
  destruct (ir_hold r1 mod 2 ^ 4 =? 8); cbn [negb]; [| rewrite go_bad_eq; reflexivity].
  mstep1 DROPBITS_eq. irnorm. rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
  mstep1 BITS_eq. irnorm. rewrite (BITSv_mod (ir_hold r1 / 2 ^ 4) 4) by lia.
  (* pc-inflate U5 (c): ivar_ref's branch, as the plain twin J6P/InflA_Head3ap: the store of len when wbits = 0, then
     the check *)
  cbn [iv_16 ivar_ref].
  assert (Hdm : 0 <= 2 ^ ((ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) < 2 ^ 32) by (split; [apply Z.pow_nonneg; lia | apply (Z.pow_lt_mono_r 2); lia]).
  (* s1 (zlib 1.4, model [14]): gs, the check, then the store (us) or nothing (aret) *)
  mstep1 (@gs_eq inflate_state).
  destruct (is_wbits s =? 0) eqn:W0; cbn [negb andb].
  - rewrite !orb_false_r.
    destruct (15 <? (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) eqn:L; [rewrite go_bad_eq; reflexivity|].
    mstep1 us_eq.
    unfold aux. cbn [iv_aux ivar_ref]. mstep1 us_eq. mstep1 us_eq. mstep1 set_adler_check_eq. mstep1 HOLD_eq. mstep1 set_mode_eq.
    rewrite INITBITS_eq. irnorm. unfold iadler32_init. unfold shl32. rewrite Z.shiftl_1_l.
    rewrite wrap32_id by exact Hdm. reflexivity.
  - destruct ((15 <? (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8) || (is_wbits s <? (ir_hold r1 / 2 ^ 4) mod 2 ^ 4 + 8)) eqn:L;
      [rewrite go_bad_eq; reflexivity|].
    mstep1 (@aret_eq unit).
    unfold aux. cbn [iv_aux ivar_ref]. mstep1 us_eq. mstep1 us_eq. mstep1 set_adler_check_eq. mstep1 HOLD_eq. mstep1 set_mode_eq.
    rewrite INITBITS_eq. irnorm. unfold iadler32_init. unfold shl32. rewrite Z.shiftl_1_l.
    rewrite wrap32_id by exact Hdm. reflexivity.
Qed.

(** E10 (      ): raw inflate: HEAD goes to TYPEDO at once *)
Lemma arm_HEAD_raw : forall s c r, is_wrap s = 0 -> arm_HEAD ivar_ref (mkW s c r) = ARun tt (mkW (iset_mode s TYPEDO) c r).
Proof. intros s c r Hw. unfold arm_HEAD. mstep1 (@gs_eq inflate_state). rewrite Hw. cbn [Z.eqb]. apply set_mode_eq. Qed.

Lemma arm_HEAD_leave : forall s c r w1,
  0 < is_wrap s < 8 -> NEEDBITS 16 (mkW s c r) = ALeave w1 -> arm_HEAD ivar_ref (mkW s c r) = ALeave w1.
Proof.
  intros s c r w1 Hw HN. unfold arm_HEAD. mstep1 (@gs_eq inflate_state). replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Hw; lia).
  rewrite abind_run, HN. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ilH : cfg := ilSx [(addr! (AddrU.f_inflate + 0x1c8)); (addr! (AddrU.f_inflate + 0xf0c))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section HeadLoop.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Definition LFIXa (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v)
    /\ getr R 1 = zw 16209 /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.
  Lemma LFIX_LFIXa : forall R, LFIX v R -> LFIXa R.
  Proof. intros R HF. unfold LFIX in HF. destruct HF as (G2 & G27 & G13 & G8 & G11 & G1 & G3 & G4). unfold LFIXa. repeat split; assumption. Qed.
  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).

  (* [comment removed for export] *)
  Definition HJS (wv h0 n0 b0 : Z) (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXa R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 14 = zw wv
    /\ getr R 27 = zw (ir_have r) /\ getr R 16 = zw (cv_I0 v + ir_next r) /\ getr R 11 = zw (cv_I0 v + ir_next r)
    /\ getr R 15 = zw (ir_bits r) /\ getr R 12 = zw (ir_bits r)
    /\ getr R 23 = zw h0 /\ getr R 26 = zw (cv_I0 v + n0) /\ getr R 19 = zw b0
    /\ ir_have r + ir_next r = h0 + n0 /\ ir_bits r = b0 + 8 * (ir_next r - n0) /\ 0 <= h0 < 2 ^ 31 /\ 0 <= b0 /\ 0 <= n0.
  Definition HJE (wv : Z) (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXa R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 14 = zw wv
    /\ getr R 20 = zw (cv_I0 v + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 12 = zw (ir_bits r).

  Ltac open_hjs HJ :=
    let X := fresh in pose proof HJ as X; unfold HJS in X;
    destruct X as (HF & G9 & G22 & G14 & G26 & G16 & G11 & G15 & G12 & G24 & G25 & G18 & E1 & E2 & Hh0 & Hb0 & Hn00); open_fixa HF.

  Definition hjs_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (27, EVar 36%nat); (16, EAdd (EVar 43%nat) (EVar 44%nat)); (11, EAdd (EVar 43%nat) (EVar 44%nat)); (15, EVar 41%nat); (12, EVar 41%nat);
     (23, EVar 45%nat); (26, EAdd (EVar 43%nat) (EVar 46%nat)); (19, EVar 47%nat)].

  Ltac lfixa_close Hfr HR :=
    unfold LFIXa, INF_FRAME;
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      first [ rewrite (Hfr n eq_refl); assumption
            | let G := fresh "G" in symex_reg HR n as G; rewrite G; first [ reflexivity | assumption | apply zw_neg_mod | f_equal; lia ]
            | match goal with |- ?G => idtac "LFIXa LEFT" G end ]
    end.

  Ltac hjs_close HR Hfr HF c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00 :=
    let Q26 := fresh in let Q22 := fresh in let Q15 := fresh in let Q12 := fresh in let Q16 := fresh in let Q11 := fresh in let Q19 := fresh in
    symex_reg HR (27%bv : reg) as Q26; symex_reg HR (25%bv : reg) as Q22; symex_reg HR (15%bv : reg) as Q15; symex_reg HR (12%bv : reg) as Q12;
    symex_reg HR (16%bv : reg) as Q16; symex_reg HR (11%bv : reg) as Q11; symex_reg HR (20%bv : reg) as Q19;
    cbn [famA] in Q22; rewrite bmod_get in Q22 by exact Hby;
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q22;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia];
    unfold HJS, HJE, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- LFIXa _ => lfixa_close Hfr HR end
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite Q26; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia); f_equal; lia
          | rewrite Q22; f_equal; lia
          | rewrite Q15; f_equal; lia
          | rewrite Q12; rewrite ?szwrap32_small by (clear - Rbits Hb; lia); f_equal; lia
          | rewrite Q16; f_equal; lia
          | rewrite Q11; f_equal; lia
          | rewrite Q19; f_equal; lia
          | clear - E1 E2 Hh0 Hb0 Hn00; lia
          | match goal with |- ?G => idtac "HJS LEFT" G end ].

  Lemma head_step_H : forall wv h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> HJS wv h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < 16 -> 0 < ir_have r -> 4 <= ir_next r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1c8))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1c8))) M s6u_rom)
               /\ HJS wv h0 n0 b0 c (pull1 c r) R1.
  Proof.
    intros wv h0 n0 b0 s c r R M HM HJ RI CI Hb Hh HN4. open_hjs HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells4_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP hjs_pins ilH 20%nat [true; true; true] (@nil (option expr)) (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64)] v r [h0; n0; b0] NoVals
      (famA c s) (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1c8))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    hjs_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00.
  Qed.

  Lemma head_step_E : forall wv h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> HJS wv h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 16 -> 16 <= ir_bits r + 8 -> 0 < ir_have r -> 4 <= ir_next r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1c8))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf0c))) M s6u_rom)
               /\ HJE wv c (pull1 c r) R1.
  Proof.
    intros wv h0 n0 b0 s c r R M HM HJ RI CI Hb Hb8 Hh HN4. open_hjs HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells4_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP hjs_pins ilH 20%nat [true; true; false] (@nil (option expr)) (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64)] v r [h0; n0; b0] NoVals
      (famA c s) (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1c8))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    hjs_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00.
  Qed.

  Lemma head_dry : forall wv h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> HJS wv h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 16 -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1c8))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros wv h0 n0 b0 s c r R M HM HRC HJ RI CI Hb Hh. open_hjs HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP hjs_pins ilH 16%nat [false] [RVal (EVar 48%nat); RVal (EVar 35%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64)] v r
      [h0; n0; b0; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1c8))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as Q26. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (26%bv : reg) as Q25. symex_reg HR1 (23%bv : reg) as Q24.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | rewrite Q26; apply zw_neg_mod
            | rewrite Q24; f_equal; clear - Hh; lia
            | rewrite Q18; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - E1 E2 Hh Hh0; lia
            | rewrite Q25; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - E1 E2 Hh Hh0; lia
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption] end
            | match goal with |- ?G => idtac "DRY LEFT" G end ].
  Qed.

  (* [comment removed for export] *)
  Lemma head_A : forall s c r R M,
    0 < is_wrap s < 8 -> LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      if 16 <=? ir_bits r
      then msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a4))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf0c))) M s6u_rom) /\ HJE (is_wrap s) c r R1
      else msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a4))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1c8))) M s6u_rom) /\ HJS (is_wrap s) (ir_have r) (ir_next r) (ir_bits r) c r R1.
  Proof.
    intros s c r R M Hw HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. assert (Hwr : 0 <= is_wrap s < 8) by (clear - Hw; lia). assert (Hw0 : is_wrap s <> 0) by (clear - Hw; lia).
    pose proof (LFIX_LFIXa R HF) as HFa.
    destruct (Z.leb_spec 16 (ir_bits r)) as [GE|LT].
    - arm_symex ilH 10%nat [false; true] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 8)] v r [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a4))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      exists R1. split; [by_run Hms|].
      symex_reg HR1 (14%bv : reg) as G14'. symex_reg HR1 (20%bv : reg) as G19'. symex_reg HR1 (27%bv : reg) as G26'. symex_reg HR1 (12%bv : reg) as G12'.
      unfold HJE. split; [lfixa_close Hfr HR1|]. regs_via Hfr; first [exact G14' | exact G19' | exact G26' | exact G12' | idtac].
    - arm_symex ilH 12%nat [false; false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 8)] v r [is_wrap s] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a4))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      exists R1. split; [by_run Hms|].
      symex_reg HR1 (14%bv : reg) as G14'. symex_reg HR1 (27%bv : reg) as G26'. symex_reg HR1 (16%bv : reg) as G16'. symex_reg HR1 (11%bv : reg) as G11'.
      symex_reg HR1 (15%bv : reg) as G15'. symex_reg HR1 (12%bv : reg) as G12'.
      unfold HJS. split; [lfixa_close Hfr HR1|]. regs_via Hfr; first [exact G14' | exact G26' | exact G16' | exact G11' | exact G15' | exact G12' | idtac].
      + clear; lia.
      + clear; lia.
      + clear - Rhv0; lia.
      + clear - Rhv0 Rnh Rnx0 CI0; lia.
      + clear - Rbits; lia.
      + clear - Rnx0; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma head_need : forall s c r R M,
    0 < is_wrap s < 8 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 4 <= ir_next r ->
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a4))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xf0c))) M s6u_rom)
        /\ HJE (is_wrap s) c r1 R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1 /\ 16 <= ir_bits r1
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a4))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
        /\ LREG_leave v (mkW s c r1) R1 /\ RINV (cv_NI v) (cv_NO v) r1 /\ same5 r r1
    | ARet _ _ => False
    end.
  Proof.
    intros s c r R M Hw HM HRC HF HV RI CI HN4.
    pose proof RI as RI'. open_rinv RI'.
    destruct (head_A s c r R M Hw HM HF HV RI) as (R1 & HA).
    destruct (Z.leb_spec 16 (ir_bits r)) as [GE|LT].
    - destruct HA as (Hms1 & HJE1). unfold NEEDBITS. rewrite NEEDBITS_k_done by (cbn; exact GE).
      exists r, R1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HJE1|]. split; [exact RI|]. split; [apply same5_refl | exact GE].
    - destruct HA as (Hms1 & HJS1).
      pose proof (need_loop v 16 (addr! (AddrU.f_inflate + 0x1c8)) (addr! (AddrU.f_inflate + 0xf0c)) (HJS (is_wrap s) (ir_have r) (ir_next r) (ir_bits r)) (HJE (is_wrap s)) C ltac:(lia)
                    (head_step_H _ _ _ _) (head_step_E _ _ _ _) (head_dry _ _ _ _)
                    8%nat s c r R1 M HM HRC HJS1 RI CI LT ltac:(cbn; clear - LT Rbits; lia) HN4) as NL.
      change (NEEDBITS_k 8 16) with (NEEDBITS 16) in NL.
      destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1]; [| | exact NL].
      + destruct NL as (r1 & R2 & E & Hms2 & HJE & RI1 & S5 & Hb1 & _). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HJE|]. split; [exact RI1|]. split; [exact S5 | clear - Hb1; lia].
      + destruct NL as (r1 & R2 & E & Hms2 & HL & RI1 & S5 & _). exists r1, R2.
        split; [exact E|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HL|]. split; [exact RI1 | exact S5].
  Qed.
End HeadLoop.
End FXG.
End InflA_Head1.
