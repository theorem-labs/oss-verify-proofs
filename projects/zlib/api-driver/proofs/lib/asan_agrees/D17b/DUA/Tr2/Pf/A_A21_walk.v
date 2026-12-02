(*                      (           /     , row A_A21,             ; api r2         , ASan pin          =
                              , lps         ): D17b/DUA/Tr2/Pf/A_A21_walk.v = THE MACHINE SEGMENTS OF ARM 21 (dsl.c OP_INF_QUERY),
   inlined in target_run on the r2 ASan pin, in the footprint form (evtF over RNG). Symbol plus offset only. WALK FIRST (   ):
   these lemmas name no contract and no callee statement; the arm top (A_A21_proof.v) waits for the ASan proof library.
   ROUTE: the 11-15 D17b/DUA/Sp/A21_segA.v (       ; relabel e9 base, replay-free by grep -c) gives the lemma names only: the
   11-15 arm 21 was a different query (inflateMark, CodesUsed, SyncPoint, Validate, Undermine); the r2 arm is dsl.c's
   OP_INF_QUERY of fa6ddf48 (want_inf ; inflateMark ; note "inf_query mark=%ld\n" ; rc = LIBERR iff mark == -65536), the plain
   twin of my P_A21 (                          ). Form:          's A_A16_walk.v (        ), whose sdA_skip is the SKIP tail
   this arm shares (target_run+0x2ba0, cited, not restated:    ); the call path ends in the shared tail
   D17b/DUA/Tr2/Sp/A_tr_tailA (A_T_TAIL = + 0x566c). The r2 instructions (                  ->                        ):
     a21A_s1  + 0x13c4: a0 = V ; a1 = NULL ; jal want_inf                                         (ra + 0x13d0)
     a21A_s2  + 0x13d0: s == NULL -> j + 0x2ba0 (A_A16_walk.sdA_skip) ; else jal inflateMark (a0 = s kept)  (ra + 0x13dc)
     a21A_s3  + 0x13dc: s2 = mark ; a1 = "inf_query mark=%ld\n" (auipc at + 0x13e0 = AddrA.p_target_run__13e0, - 840 lands
                        on AddrA.d___str__64: the pin's bytes there are that text) ; a0 = V ; a2 = mark ; jal dsl_note
                                                                                                   (ra + 0x13f4)
     a21A_s4  + 0x13f4: a0 = mark xor -65536 ; s8 = (a0 == 0) ; j + 0x276c ; s6 = [S1 + 456] (the shadow base) ;
                        j the shared tail + 0x566c (A_tr_tailA.A_T_TAIL). s4 (the op index) is never written.
   WHAT DIFFERS FROM THE PLAIN TWIN: V in s10, the result in s8, the op index stays in s4 (callee-saved across the calls),
   the format at AddrA.d___str__64; 0 __asan_report call sites (       row A_A21). seqz_mark21A: my plain walk's seqz_mark21
   (   ) in the ASan zstep's form. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_tr_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A16_walk.   (* sdA_skip: the shared SKIP tail, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** [seqz] of (mark xor -65536) as the walk computes it (lui         = -65536 sign-extended); my plain walk's seqz_mark21
    (   ) in the form the ASan walk's zstep leaves (mod 2^64 for the plain walk's land) *)
Lemma seqz_mark21A : forall mark, -2^63 <= mark < 2^63 ->
  Z.b2z (Z.lxor (mark mod 18446744073709551616) 18446744073709486080 <? 1) = (if mark =? - 65536 then 1 else 0).
Proof.
  intros mark R. destruct (Z.eqb_spec mark (- 65536)) as [E|NE].
  - subst mark. vm_compute. reflexivity.
  - change 18446744073709551616 with (2^64).
    assert (U : 0 <= mark mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
    assert (NU : mark mod 2^64 <> 18446744073709486080).
    { intros H. apply NE. destruct (Z.lt_ge_cases mark 0).
      - rewrite <- (Z.mod_add mark 1 (2^64)) in H by lia. rewrite Z.mod_small in H by lia. lia.
      - rewrite Z.mod_small in H by lia. lia. }
    assert (NN : 0 <= Z.lxor (mark mod 2^64) 18446744073709486080) by (apply Z.lxor_nonneg; lia).
    assert (NZ : Z.lxor (mark mod 2^64) 18446744073709486080 <> 0) by (intros H; apply NU; apply Z.lxor_eq_0_iff; exact H).
    destruct (Z.ltb_spec (Z.lxor (mark mod 2^64) 18446744073709486080) 1); [lia| reflexivity].
Qed.

Definition A21_ENTRY : Z := (addr! (AddrA.f_target_run + 0x13c4)).       (** = ArmStmtA.A_ARM_ENTRY 21 *)
Definition A21_RET_WI : Z := (addr! (AddrA.f_target_run + 0x13d0)).      (** ra of [jal want_inf] *)
Definition A21_RET_MARK : Z := (addr! (AddrA.f_target_run + 0x13dc)).    (** ra of [jal inflateMark] *)
Definition A21_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x13f4)).    (** ra of [jal dsl_note] *)
Definition A21_SKIP : Z := (addr! (AddrA.f_target_run + 0x2ba0)).        (** the skip tail (want_inf NULL) = A_A16_walk.A16_SKIP *)
Definition A_FMT_inf_queryA : Z := AddrA.d___str__64.                   (** "inf_query mark=%ld\n" *)

Lemma A21_SKIP_eq : A21_SKIP = A_A16_walk.A16_SKIP.
Proof. reflexivity. Qed.

Section Seg21.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1) and V (s10) *)

  (* the register file between the arm's segments (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11
     t3 .. t6): sp = s1 = S1, s10 = V; every other register is a variable of the lemma *)

  (** [a21A_s1]: + 0x13c4: a0 = V ; a1 = NULL ; jal want_inf *)
  Lemma a21A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A21_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_want_inf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A21_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A21_ENTRY, A21_RET_WI in *.
    (* mv a0,s10 ; li a1,0 ; jal want_inf *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a21A_s2]: + 0x13d0, back from want_inf (a0 = s): s == NULL -> + 0x2ba0 ; else inflateMark(s) *)
  Lemma a21A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A21_SKIP) fc None m (seg_rom psegs))) ->
    (pv <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A21_RET_MARK) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateMark) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A21_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR KS KC.
    unfold A21_RET_WI, A21_SKIP, A21_RET_MARK in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x13d0))) by (cbn; lia).
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B0. try clear B0.
      (* j + 0x2ba0 *)
      zstep. exact (KS eq_refl).
    - brF_t B0. try clear B0.
      (* jal inflateMark *)
      zstep. exact (KC P1).
  Qed.

  (** [a21A_s3]: + 0x13dc, back from inflateMark (a0 = mark): s2 = mark ; dsl_note(V, "inf_query mark=%ld\n", mark) *)
  Lemma a21A_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (mw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A21_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_inf_queryA) mw
                              x13 x14 x15 x16 x17 mw x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) mw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A21_RET_MARK)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A21_RET_MARK, A21_RET_NOTE, A_FMT_inf_queryA in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x13dc))) by (cbn; lia).
    (* mv s2,a0 ; auipc a0 ; add a1,a0,-840 ; mv a0,s10 ; mv a2,s2 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a21A_s4]: + 0x13f4, back from dsl_note (s2 = mark): a0 = mark xor -65536 ; s8 = (mark == -65536) ; j + 0x276c ;
      s6 = [S1 + 456] ; j the shared tail + 0x566c *)
  Lemma a21A_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (mark : Z) (shw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^63 <= mark < 2^63 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 456) [C8 shw] -> rng RNG (S1 + 456) 8 ->
    (forall y10 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz mark) x19 x20 x21 shw x23 (wz (if mark =? - 65536 then 1 else 0)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_T_TAIL) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz mark) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A21_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MR S0 S1H C456 R456 K. unfold A21_RET_NOTE, A_T_TAIL in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x13f4))) by (cbn; lia).
    (* lui a0,        ; xor a0,s2,a0 ; seqz s8,a0 *)
    zstep. zstep. zstep.
    rewrite (seqz_mark21A mark MR).
    (* j + 0x276c ; ld s6,456(s1) ; j + 0x566c *)
    zstep. zstep. zstep. eapply K.
  Qed.
End Seg21.
