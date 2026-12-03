(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, second mechanical pass: 3 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1ChA5.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): CHECK, part 5: NEEDBITS(32) against the model, and frame 376.
   - csh / cse: CHECK's loop relation at its head (+0xb98; a1 = a4 = next, a5 = bits) and past it (+0x1df0; a7 =
     next), with a3 = wrap and s5 = wrap's shadow address (CHECK's head sets both, the loop keeps them);
   - ick_trip, ick_dryR, ick_loopn (InflGzTmA2.gloop), ick_nb from the arm;
   - lmemA_out: out (frame 376) := x, the twin of InflMemS6a.lmemA_next for frame 496.
   zlib 1.4 (pc-inflate           , after InflG1ChA1's 1.4 walks): wrap's shadow address is in s7 (x23, 1.3.1: s5),
   and past the loop (+0x13b0) next is in s10 (x26, 1.3.1: a7). So csh / cse state R 23 for the shadow address and
   cse states R 26 = next; ick_nb passes LVARSA's R 26 = next where 1.3.1 passed frame 496's cell. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1LibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1ChA1.
(* pc-inflate             gloop and lmemA_in_at come from the byte copies in InflG1LibA (no longer from InflGzTmA2 /
   InflGzExlA9, whose 1.4 ports are mmap-port's); InflA_ClR11a dropped (no name of it is used here) *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

Section Out.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Lemma ia_rd_r_f376 : ictxA v -> forall a n, ia_rd_r v a n -> disj_franges [(FA + 432, 8)] a n.
  Proof.
    intros C. pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_r, ia_frd_v in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - lia.
    - exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sI v C x ltac:(lia))) ltac:(lia)).
    - destruct H.
    - exact (proj1 (proj2 (ia_d_sW v C x ltac:(lia))) ltac:(lia)).
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS FA (sp - FA) P len x Am_F' (ia_shz_am v C P len HinP HL) HL ltac:(lia) Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS FA (sp - FA) NF IA_NFR x Am_F' Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

  (** out (frame 376) := x *)
  Lemma lmemA_out : forall (w : iw) (x : Z) (M : word -> option byte),
    ictxA v -> LMEMA v w M -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_r w (irset_out (w_r w) x)) (wbytes M (zw (FA + 432)) (Z_to_le_bytes 8 x)).
  Proof.
    intros w x M C HM Hput.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (Am_C & Am_F & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (HA : agree_out [(FA + 432, 8)] M (wbytes M (zw (FA + 432)) (Z_to_le_bytes 8 x))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes' in Hy. lia. }
    apply (lmemA_rgen v w (wset_r w (irset_out (w_r w) x)) M _ _ C HM HA (fun y Hy => wbytes_grows _ _ _ y Hy));
      cbn [wset_r w_s w_c w_r ir_put ir_next ir_out ir_ret irset_out].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. apply (la_map_f _ _ _ HM).
      cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
    - exact (ia_rd_r_f376 C).
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS FA (sp - FA) CS IA_CSTK y Am_F' Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
    - reflexivity.
    - reflexivity.
    - intros M0 H. exact H.
    - eapply cells_agree_out; [exact HA | | lia | lia | lia | exact (la_out _ _ _ HM)].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
    - apply cell_write_other; [exact (la_putc _ _ _ HM) | lia | zg | lia
                              | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
    - apply cell_write_other; [exact (la_nextc _ _ _ HM) | lia | zg | lia
                              | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
    - apply cell_write_same; [lia | zg].
    - apply cell_write_other; [exact (la_retc _ _ _ HM) | lia | zg | lia
                              | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
  Qed.

  (** zlib 1.4 (pc-inflate           ): CHECK's calls spill left (t4) to frame 112, a slot no cell of LMEMA names
      (ia_fslots has 104 and 120, the VAR cells are 288 / 424 / 432 / 496, the save area is above FA + 536) *)
  Lemma ia_rd_r_f112 : ictxA v -> forall a n, ia_rd_r v a n -> disj_franges [(FA + 112, 8)] a n.
  Proof.
    intros C. pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_r, ia_frd_v in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - lia.
    - exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sI v C x ltac:(lia))) ltac:(lia)).
    - destruct H.
    - exact (proj1 (proj2 (ia_d_sW v C x ltac:(lia))) ltac:(lia)).
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS FA (sp - FA) P len x Am_F' (ia_shz_am v C P len HinP HL) HL ltac:(lia) Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS FA (sp - FA) NF IA_NFR x Am_F' Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

  Lemma lmemA_f112 : forall (w : iw) (x : Z) (M : word -> option byte),
    ictxA v -> LMEMA v w M -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v w (wbytes M (zw (FA + 112)) (Z_to_le_bytes 8 x)).
  Proof.
    intros w x M C HM Hput.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (Am_C & Am_F & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (HA : agree_out [(FA + 112, 8)] M (wbytes M (zw (FA + 112)) (Z_to_le_bytes 8 x))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes' in Hy. lia. }
    apply (lmemA_rgen v w w M _ _ C HM HA (fun y Hy => wbytes_grows _ _ _ y Hy)).
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. apply (la_map_f _ _ _ HM).
      cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
    - exact (ia_rd_r_f112 C).
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS FA (sp - FA) CS IA_CSTK y Am_F' Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
    - reflexivity.
    - reflexivity.
    - intros M0 H. exact H.
    - eapply cells_agree_out; [exact HA | | lia | lia | lia | exact (la_out _ _ _ HM)].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
    - apply cell_write_other; [exact (la_putc _ _ _ HM) | lia | zg | lia
                              | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
    - apply cell_write_other; [exact (la_nextc _ _ _ HM) | lia | zg | lia
                              | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
    - apply cell_write_other; [exact (la_outc _ _ _ HM) | lia | zg | lia
                              | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
    - apply cell_write_other; [exact (la_retc _ _ _ HM) | lia | zg | lia
                              | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
  Qed.
End Out.

Section DB.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Definition csh (wrap : Z) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 29 = zw (ir_left r) /\ getr R 11 = zw (I0 + ir_next r) /\ getr R 14 = zw (I0 + ir_next r)
    /\ getr R 15 = zw (ir_bits r) /\ getr R 13 = zw wrap /\ getr R 23 = zw ((S + 16) / 2 ^ 3 + 2147450880)
    /\ RGA v w /\ ir_bits r <= 31.
  Definition cse (wrap : Z) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 29 = zw (ir_left r) /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 13 = zw wrap
    /\ getr R 23 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ RGA v w /\ 32 <= ir_bits r.

  Lemma ick_trip : forall (wrap : Z) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                          (M : word -> option byte),
    csh wrap (mkW s c r) R -> ir_have r <> 0 -> shz s6a_segs M I0 NI ->
    cell s6a_segs M (I0 + ir_next r) 1 (arr_get (ic_input c) (ir_next r)) ->
    exists R',
      (ir_bits r <= 23 /\ mstepsF s6a_segs RNG (mkst R (zw ick_H) M s6a_rom) (mkst R' (zw ick_H) M s6a_rom)
       /\ csh wrap (pull1 (mkW s c r)) R')
      \/ (24 <= ir_bits r /\ mstepsF s6a_segs RNG (mkst R (zw ick_H) M s6a_rom) (mkst R' (zw ick_X) M s6a_rom)
          /\ cse wrap (pull1 (mkW s c r)) R').
  Proof using C FP.
    intros wrap s c r R M HT H0 Zi Cb.
    destruct HT as (HF & G24 & G26 & G19 & G30 & G11 & G14 & G15 & G13 & G21 & RG & Hb31).
    cbn [w_r] in G24, G26, G19, G30, G11, G14, G15, Hb31.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
    cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
    pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs.
    destruct (Z_le_gt_dec (ir_bits r) 23) as [B23|B24].
    - destruct (ick_step_h M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G14 G15 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs B23)
        as (R' & MS & R'_26 & R'_19 & R'_15 & R'_24 & R'_11 & R'_14 & R'_17 & FR).
      exists R'. left. split; [exact B23|]. split; [exact MS|].
      unfold csh. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [rewrite R'_11, Enext; f_equal; lia|].
      split; [rewrite R'_14, Enext; f_equal; lia|].
      split; [rewrite R'_15, Ebits; reflexivity|].
      split; [iaA_keepr; exact G13|].
      split; [iaA_keepr; exact G21|].
      split; [exact RG1 | rewrite Ebits; lia].
    - destruct (ick_step_e M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G14 G15 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs ltac:(lia))
        as (R' & MS & R'_26 & R'_19 & R'_15 & R'_24 & R'_11 & R'_14 & R'_nx & FR).
      exists R'. right. split; [lia|]. split; [exact MS|].
      unfold cse. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [rewrite R'_nx, Enext; f_equal; lia|].
      split; [iaA_keepr; exact G13|].
      split; [iaA_keepr; exact G21|].
      split; [exact RG1 | rewrite Ebits; lia].
  Qed.

  Lemma ick_dryR : forall (wrap : Z) (w0 : iw) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                          (M : word -> option byte),
    csh wrap (mkW s c r) R -> ir_have r = 0 -> LMEMA v w0 M -> ir_ret (w_r w0) = ir_ret r ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ick_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ LREGA_leave v (mkW s c r) R'.
  Proof using C FP.
    intros wrap w0 s c r R M HT H0 HM Ert.
    destruct HT as (HF & G24 & G26 & G19 & G30 & G11 & G14 & G15 & G13 & G21 & RG & Hb31).
    cbn [w_r] in G24, G26, G19, G30, G11, G14, G15, Hb31.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof RG as (Rn & Rh & Rnh & _). cbn [w_r] in Rn, Rh, Rnh.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (G24' : getr R 27 = zw 0) by (rewrite G24, H0; reflexivity).
    pose proof (la_retc _ _ _ HM) as C296. rewrite Ert in C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368.
    pose proof (la_sh _ _ _ HM) as (_ & Zz & _).
    destruct (ick_dry RNG M R FA ZP (I0 + ir_next r) (ir_ret r mod 2 ^ 64) G24' G14 F9 F25 ltac:(lia)
                HFA HZ HZa Hrt AmZ Zz C296' C368 FpF FpZs)
      as (R2 & MS2 & R2_21 & R2_27 & FR2).
    exists R2. split; [exact MS2|].
    cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
    split; [iaA_keepr; repeat split; assumption|].
    split; [split; [exact R2_21|]; iaA_keepr; repeat split; assumption|].
    rewrite R2_27. apply zw_neg_mod.
  Qed.

  Lemma ick_loopn : forall (wrap : Z) (s : inflate_state) (c : icall) (r : iregs) (n0 : Z) (R : bvmap 5 word)
                           (M : word -> option byte),
    LMEMA v (mkW s c (irset_next r n0)) M -> csh wrap (mkW s c r) R ->
    exists R' r1,
      ((NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw ick_H) M s6a_rom) (mkst R' (zw ick_X) M s6a_rom)
        /\ cse wrap (mkW s c r1) R')
       \/ (NEEDBITS 32 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw ick_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros wrap s c r n0 R M HM HT1.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HT1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG0 & Hb31). cbn [w_r] in Hb31.
    pose proof RG0 as (_ & _ & _ & Rb0 & _). cbn [w_r] in Rb0.
    pose proof (la_sh _ _ _ HM) as (_ & _ & Zi & _).
    set (P := fun (w : iw) (Rx : bvmap 5 word) =>
                w_s w = s /\ w_c w = c /\ ir_ret (w_r w) = ir_ret r /\ csh wrap w Rx).
    assert (HP0 : P (mkW s c r) R) by (unfold P; cbn [w_s w_c w_r]; split; [reflexivity|]; split; [reflexivity|];
                                       split; [reflexivity | exact HT1]).
    destruct (gloop v RNG 32 ick_H ick_X M P (cse wrap)
                ltac:(intros w Rx (_ & _ & _ & HT); pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B);
                      cbv zeta in B; lia)
                ltac:(intros [s' c' r'] Rx (_ & _ & _ & HT) Hh;
                      pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG & B); cbv zeta in B; cbn [w_r] in B, Hh;
                      pose proof RG as (_ & Rh & _ & Rb & _); cbn [w_r] in Rh, Rb;
                      destruct (RGA_pull1 v C (mkW s' c' r') RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
                        as (_ & _ & Eb & _); cbn [w_r] in Eb |- *; exact Eb)
                ltac:(intros [s' c' r'] Rx (Es & Ec & Er & HT) Hh; cbn [w_s w_c w_r] in Es, Ec, Er, Hh; subst s' c';
                      pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG & B); cbv zeta in B; cbn [w_r] in B;
                      pose proof RG as (Rn & Rh & Rnh & _); cbn [w_r] in Rn, Rh, Rnh;
                      pose proof (lmemA_in_at v _ M (ir_next r') HM ltac:(lia)) as Cb; cbn [w_c] in Cb;
                      destruct (RGA_pull1 v C (mkW s c r') RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
                        as (_ & _ & Eb & _); cbn [w_r] in Eb;
                      destruct (ick_trip wrap s c r' Rx M HT Hh (Zi ltac:(lia)) Cb) as (R' & [(B7 & MS & HT') | (B8 & MS & HE')]);
                      exists R'; [left | right]; (split; [cbn [w_r]; rewrite Eb; lia|]); (split; [exact MS|]);
                      [unfold P; cbn [pull1 w_s w_c w_r wset_r ir_ret]; split; [reflexivity|]; split; [reflexivity|];
                       split; [exact Er | exact HT'] | exact HE'])
                ltac:(intros [s' c' r'] Rx (Es & Ec & Er & HT) Hh; cbn [w_s w_c w_r] in Es, Ec, Er, Hh; subst s' c';
                      exact (ick_dryR wrap (mkW s c (irset_next r n0)) s c r' Rx M HT Hh HM
                               ltac:(cbn [w_r ir_ret irset_next]; symmetry; exact Er)))
                8%nat (mkW s c r) R HP0 ltac:(cbn [w_r]; pose proof RG0 as (_ & _ & _ & Rb & _); cbn [w_r] in Rb; lia))
      as (R' & [s1 c1 r1] & RES & Es & Ec & Ep & Eo & Er & Ei & El).
    cbn [w_s w_c w_r] in Es, Ec, Ep, Eo, Er, Ei, El. subst s1 c1.
    exists R', r1. split; [| repeat split; assumption].
    unfold NEEDBITS. exact RES.
  Qed.

  (** NEEDBITS(32) from CHECK's arm (wrap <> 0); frame 496 holds next *)
  Lemma ick_nb : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LFIXA v R -> LVARSA v (mkW s c r) R -> RGA v (mkW s c r) ->
    0 <= is_wrap s < 8 -> is_wrap s <> 0 ->
    exists R' r1,
      ((NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw ick_A) M s6a_rom) (mkst R' (zw ick_X) M s6a_rom)
        /\ cse (is_wrap s) (mkW s c r1) R')
       \/ (NEEDBITS 32 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw ick_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros s c r R M HM HF HV RG Hw8 Hw0.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as C16.
    cbn [is_wrap iset_head w_s] in C16.
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_nextc _ _ _ HM) as C496. cbn [w_r] in C496.
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    destruct (Z_le_gt_dec 32 (ir_bits r)) as [B32|B31].
    { destruct (ick_skip M R FA S (is_wrap s) (I0 + ir_next r) (ir_bits r) RNG F9 F25 F22' F7 V19 HFA HFAa HS HSa Hw8
                  ltac:(lia) ltac:(lia) DS AmS AmF Zs C400 C16 V21 C488 ltac:(intros y Hy; apply MS; lia)
                  FpF FpS FpSs Hw0 B32) as (R1 & MS1 & R1_13 & R1_17 & R1_21 & FR1).
      exists R1, r. split; [left|].
      - split; [exact (needbits_k_done 8 32 (mkW s c r) B32)|]. split; [exact MS1|].
        unfold cse. cbv zeta. cbn [w_r].
        split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
        split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
        split; [exact R1_17|]. split; [exact R1_13|]. split; [exact R1_21|]. split; [exact RG | exact B32].
      - repeat split; reflexivity. }
    destruct (ick_head M R FA S (is_wrap s) (I0 + ir_next r) (ir_bits r) RNG F9 F25 F22' F7 V19 HFA HFAa HS HSa Hw8
                ltac:(lia) ltac:(lia) DS AmS AmF Zs C400 C16 V21 C488 ltac:(intros y Hy; apply MS; lia)
                FpF FpS FpSs Hw0 ltac:(lia))
      as (R1 & MS1 & R1_13 & R1_21 & R1_11 & R1_14 & R1_15 & FR1).
    assert (HT1 : csh (is_wrap s) (mkW s c r) R1).
    { unfold csh. cbv zeta. cbn [w_r].
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
      split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
      split; [exact R1_11|]. split; [exact R1_14|]. split; [exact R1_15|]. split; [exact R1_13|].
      split; [exact R1_21|]. split; [exact RG | lia]. }
    pose proof (lmemA_rset v (mkW s c r) (irset_next r (ir_next r)) M HM eq_refl eq_refl eq_refl eq_refl) as HM0.
    cbn [wset_r] in HM0.
    destruct (ick_loopn (is_wrap s) s c r (ir_next r) R1 M HM0 HT1)
      as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & Ep & Eo & Er & Ei & El).
    - exists R2, r1. split; [left | repeat split; assumption].
      split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact HE2].
    - exists R2, r1. split; [right | repeat split; assumption].
      split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact LR].
  Qed.
End DB.
End FXG.
