(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the hard NU chain: HNE-2 A7's NU forms out; RGA_of_pinvc keeps the lead's statement (the gz_header texts cite it) and cl_go loses my world's next premise; arm_CODELENS_W is arm_stmtA_W CODELENS HP (the lead's) with LENH : arm_stmtA_L7 LEN_ (lead: arm_stmtA_L LEN_) *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (1) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR11a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): CODELENS over the relation, part 11: CODELENS's arm.
   - cl_go: from ENTRYA_W at pca_arm CODELENS (+0x165c), InflA_Cl1a's entry walks (frames 496 / 112 / 504 := next,
     left, nlen's shadow address), to the loop's head with iclr (have < nlen + ndist) or to its end with iclE. At 1.4
     ENTRYA_W has frame 496 stale (LMEMAN); the entry's store of s10 makes it LMEMA. t6 = S + 108 is ENTRYA_W's
     (InflA_G4Sa.LFIXA_W,       's): the missing-end-of-block exit reaches the dispatch with the entry's t6.
   - arm_CODELENS_W: arm_stmtA_W CODELENS HP, from Section hypotheses HP_mf (HP across MFRAMEA0), ITC (itcall_ia) and
     LENH (LEN_'s arm from ENTRYA_L7, InflA_LenWa: the DISTS-built path does not reload t2): the loop (iclr_loop),
     its end (icl_end), BAD's arm or inf_leave, against J6U's arm_CODELENS_after and InflA_ClR8a's arm_CODELENS_badA /
     _leaveA; pinvc along the loop (cw_pinvc) and put's bound at the result (dispatch_okc).
   The 1.3.1 text was        's (          ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR10b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import IvA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma icl_A_eq : icl_A = pca_arm CODELENS.
Proof. vm_compute. reflexivity. Qed.

Section Go.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply cell_write_other; [| lia | zg | lia | rewrite ?length_Z_to_le_bytes'; zg
                                    | rewrite ?length_Z_to_le_bytes'; zg]);
    first [assumption | apply cell_write_same; [lia | zg]].

  (** the C locals' and the input's bounds, from pinvc (the lead's statement: the gz_header texts cite it) *)
  Lemma RGA_of_pinvc : forall w, pinvc NI NO WN TOT0 w -> RGA v w.
  Proof using.
    intros w P. destruct P as (_ & LR & _). unfold LRNGq in LR. cbv zeta in LR.
    destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & Rb
                    & Rho & Rin & _).
    unfold RGA. cbv zeta.
    refine (conj Rn (conj Rh (conj Rnh (conj Rb (conj Rho (conj _ (conj _ Rin))))))); lia.
  Qed.

  (** put's bound at an arm's result, from apostc *)
  Lemma res_put_of_apostc : forall w res, apostc NI NO WN TOT0 w res -> res_put_le NO res.
  Proof using.
    assert (K : forall w, LRNGq NI NO WN TOT0 w -> ir_put (w_r w) <= NO).
    { intros w LR. unfold LRNGq in LR. cbv zeta in LR.
      repeat match goal with H : _ /\ _ |- _ => destruct H end. lia. }
    intros w res H. destruct res as [u w'|w'|rc w']; cbn [apostc res_put_le] in *.
    - destruct H as ((_ & LR & _) & _). exact (K w' LR).
    - destruct H as (LR & _). exact (K w' LR).
    - destruct H as (LR & _). exact (K w' LR).
  Qed.

  (** the arm's entry: to the loop's head or its end *)
  Lemma cl_go : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    ENTRYA_W v (mkW s c r) R M -> getr R 31 = zw (S + 108) ->   (* t6, kept to the missing-end-of-block exit *)
    pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = CODELENS ->
    exists R' M',
      (is_have s < is_nlen s + is_ndist s
       /\ mstepsF s6a_segs RNG (mkst R (zw (pca_arm CODELENS)) M s6a_rom) (mkst R' (zw icl_H) M' s6a_rom)
       /\ iclr v (mkW s c r) M (mkW s c r) R' M')
      \/ (is_nlen s + is_ndist s <= is_have s
          /\ mstepsF s6a_segs RNG (mkst R (zw (pca_arm CODELENS)) M s6a_rom) (mkst R' (zw icl_E) M' s6a_rom)
          /\ iclE v (mkW s c r) M (mkW s c r) R' M').
  Proof using C FP.
    intros s c r R M HE H31 PI Hm.
    destruct HE as (HMn & HX & HF & HV & C488).
    pose proof (RGA_of_pinvc _ PI) as RG.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_clinv_of_pinvc _ _ _ _ _ PI Hm) as CI. cbn [w_s] in CI.
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    destruct (ctab_lenbits s Cok) as (ELC & Hlb & _).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    destruct (lmemAn_open v _ M (conj HMn C488)) as (r0 & HM0 & _).
    pose proof (la_sh _ _ _ HM0) as (Zs & _).
    pose proof (ia_fs v _ _ 144 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C120.
    pose proof (ia_fs v _ _ 136 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C112.
    pose proof (ia_fs v _ _ 208 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C216.
    pose proof (ia_fs v _ _ 184 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C192.
    pose proof (ia_fs v _ _ 176 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C176.
    assert (Cnl : cell s6a_segs M (S + 148) 4 (is_nlen s))
      by exact (isl_nlen s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM0)).
    assert (Cnd : cell s6a_segs M (S + 152) 4 (is_ndist s))
      by exact (isl_ndist s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM0)).
    assert (Chv : cell s6a_segs M (S + 156) 4 (is_have s))
      by exact (isl_have s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM0)).
    assert (Clb' : cell s6a_segs M (S + 136) 4 (is_lenbits s))
      by exact (isl_lenbits s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM0)).
    assert (Clc : cell s6a_segs M (S + 120) 8 (S + 1384)).
    { pose proof (isl_lencode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM0)) as X.
      cbn [iset_head is_lencode w_s wset_r] in X. rewrite ELC in X. cbn [codeptr_addr] in X.
      replace (S + 1384 + 4 * 0) with (S + 1384) in X by lia. exact X. }
    assert (W0 : forall y : word, (FA + 112 <= bv_unsigned y < FA + 120) \/ (FA + 496 <= bv_unsigned y < FA + 512) ->
                 M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM0); lia).
    (* LFIXA_W's facts as hypotheses, whatever their order *)
    pose proof HF as HFw. unfold LFIXA_W in HFw.
    repeat match type of HFw with _ /\ _ => let H1 := fresh "Fw" in destruct HFw as [H1 HFw] end.
    pose proof HV as (V26 & V27 & V20 & V19 & V29). cbn [w_r] in V26, V27, V20, V19, V29.
    (* the entry's three frame stores: next (frame 496), left (frame 112), nlen's shadow address (frame 504) *)
    set (M1 := wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r)))
                              (zw (FA + 112)) (Z_to_le_bytes 8 (ir_left r)))
                      (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 148) / 2 ^ 3 + 2147450880))).
    assert (HM1 : LMEMA v (mkW s c r) M1).
    { pose proof (lmemAn_next v (mkW s c r) M C (conj HMn C488) Rput) as H1. cbn [w_r] in H1.
      pose proof (lmemA_tmp v C _ _ 112 (ir_left r) H1 ltac:(lia) ltac:(lia) Rput) as H2.
      exact (lmemA_tmp v C _ _ 504 ((S + 148) / 2 ^ 3 + 2147450880) H2 ltac:(lia) ltac:(lia) Rput). }
    assert (C488' : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (unfold M1; wo).
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1.
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    assert (C112' : cell s6a_segs M1 (FA + 112) 8 (ir_left r)) by (unfold M1; wo).
    assert (C504' : cell s6a_segs M1 (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880)) by (unfold M1; wo).
    assert (KP : clkeep (mkW s c r) (mkW s c r)) by (unfold clkeep; repeat split; reflexivity).
    destruct (Z_lt_le_dec (is_have s) (is_nlen s + is_ndist s)) as [Hlt|Hge].
    - pose proof (icl_go_loop M R FA S (I0 + ir_next r) (is_have s) (is_nlen s) (is_ndist s) (is_lenbits s) (ir_have r)
                    (ir_left r)) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_15 & R1_17 & R1_16 & R1_5 & R1_7 & R1_28 & R1_14 & R1_26 & R1_12 & FR1).
      unfold icl_go_mem in MS1. fold M1 in MS1.
      exists R1, M1. left. split; [exact Hlt|]. split; [rewrite <- icl_A_eq; exact MS1|].
      unfold iclr. cbv zeta. cbn [w_s w_c w_r].
      split; [exact HM1|]. split; [exact C488'|]. split; [exact MF1|]. split; [exact HX|]. split; [exact RG|].
      split; [exact KP|].
      split; [unfold LFIXc, LFIXcp; iaA_keepr; repeat split; iaA_sa|].
      split; [iaA_keepr; exact V20|]. split; [iaA_keepr; exact V19|].
      split; [exact R1_7|]. split; [iaA_keepr; exact V27|]. split; [exact R1_28|].
      split; [exact C112'|].
      split; [exact R1_15|]. split; [exact R1_17|]. split; [exact R1_16|].
      split; [exact R1_5|]. split; [exact R1_14|]. split; [exact R1_26|]. split; [exact R1_12|].
      split; [exact C504'|]. split; [exact Hm | exact CI].
    - pose proof (icl_go_exit M R FA S (I0 + ir_next r) (is_have s) (is_nlen s) (is_ndist s) (is_lenbits s) (ir_have r)
                    (ir_left r)) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_15 & R1_17 & R1_26 & R1_12 & FR1).
      unfold icl_go_mem in MS1. fold M1 in MS1.
      exists R1, M1. right. split; [exact Hge|]. split; [rewrite <- icl_A_eq; exact MS1|].
      unfold iclE. cbv zeta. cbn [w_s w_c w_r].
      split; [exact HM1|]. split; [exact C488'|]. split; [exact MF1|]. split; [exact HX|]. split; [exact RG|].
      split; [exact KP|].
      split; [unfold LFIXc, LFIXcp; iaA_keepr; repeat split; iaA_sa|].
      split; [iaA_keepr; exact V20|]. split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V27|].
      split; [exact C112'|]. split; [exact R1_26|]. split; [exact R1_12|].
      split; [exact C504'|]. split; [exact Hm|]. split; [exact CI | exact Hge].
  Qed.
End Go.

(** ** CODELENS's arm *)
Section Arm.
  Variable HP : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
    ictxA v -> HP v RNG M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HP v RNG M'.
  Hypothesis ITC : forall (v : icvA) (RNG : footprint), ictxA v -> IAFP v RNG -> itcall_ia v (HP v RNG) RNG.
  Hypothesis LENH : arm_stmtA_L7 LEN_.   (*            1.4: LEN_'s arm from ENTRYA_L7 (t2 not reloaded) *)

  Theorem arm_CODELENS_W : arm_stmtA_W CODELENS HP.
  Proof using HP_mf ITC LENH.
    intros v RNG w R M C FP Hm HE PI HPM.
    destruct w as [s c r]. cbn [w_s] in Hm.
    pose proof (fun p0 p1 M0 M1 H MF H0 H1 => HP_mf v RNG p0 p1 M0 M1 C H MF H0 H1) as HPmf.
    pose proof (ITC v RNG C FP) as ITC'.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    destruct (InfcLoop.dispatch_okc ivar_16 (ca_flush v) (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia)
                (mkW s c r) PI)
      as (_ & AP).
    pose proof (res_put_of_apostc v _ _ AP) as PB.
    rewrite (disp_CODELENS (ca_flush v) (mkW s c r) Hm) in PB |- *.
    pose proof (RGA_of_pinvc v _ PI) as RG. pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _).
    cbn [w_r] in Rput.
    (* t6 = S + 108: InflA_G4Sa.LFIXA_W's (      's), found by its type *)
    assert (H31 : getr R 31 = zw (ca_S v + 108)).
    { destruct HE as (_ & _ & HFq & _). unfold LFIXA_W in HFq.
      repeat match type of HFq with _ /\ _ => let H1 := fresh "Fq" in destruct HFq as [H1 HFq] end.
      first [iaA_sa | exact HFq]. }
    destruct (cl_go v C RNG FP s c r R M HE H31 PI Hm) as (R1 & M1 & [(Hlt & MS1 & HR1) | (Hge & MS1 & HE1)]).
    - pose proof HR1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CI1').
      pose proof CI1' as (CnL & CnD & CH & _). cbn [w_s] in CnL, CnD, CH.
      pose proof (iclr_loop v C RNG FP 321 (mkW s c r) M (mkW s c r) R1 M1 HR1 Hlt
                    ltac:(cbn [w_s Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as L.
      destruct (codelens_while 321 (mkW s c r)) as [u w'|wl|rc wl] eqn:EW; [| | destruct L].
      + destruct u. destruct L as (R2 & M2 & [(MS2 & HE2) | (MS2 & RP & HB)]).
        * destruct w' as [s' c' r'].
          pose proof HE2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm' & _).
          cbn [w_s] in Hm'.
          assert (NB : is_mode s' <> BAD) by (rewrite Hm'; unfold CODELENS, BAD; lia).
          pose proof (cw_pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia) 321 _ _ PI Hm EW NB) as PI'.
          iv16; iv16_in PB; rewrite (arm_CODELENS_after (ca_flush v) (mkW s c r) s' c' r' EW NB) in PB |- *.
          destruct (icl_end v C RNG FP (HP v RNG) HPmf ITC' LENH (mkW s c r) M s' c' r' R2 M2 HE2 HPM PI' PB)
            as (R3 & M3 & pc3 & MS3 & POST & HP3).
          exists R3, M3, pc3.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          split; [exact POST | exact HP3].
        * rewrite (arm_CODELENS_badA (ca_flush v) (mkW s c r) w' EW HB) in PB |- *.
          destruct RP as (HE3 & SB3 & MF3).
          exists R2, M2, (pca_arm BAD).
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
          split; [cbn [arm_postA]; split; [rewrite HB; reflexivity|]; split; [exact HE3|];
                  split; [exact SB3 | exact (MFRAMEA_of0 v _ _ _ _ MF3)]|].
          cbn [res_put_le] in PB. exact (HPmf _ _ _ _ HPM MF3 ltac:(cbn [w_r]; lia) PB).
      + rewrite (arm_CODELENS_leaveA (ca_flush v) (mkW s c r) wl EW) in PB |- *.
        destruct L as (R2 & M2 & MS2 & LP & MF3).
        exists R2, M2, pca_leave.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        split; [cbn [arm_postA]; split; [reflexivity|]; split; [exact LP | exact (MFRAMEA_of0 v _ _ _ _ MF3)]|].
        cbn [res_put_le] in PB. exact (HPmf _ _ _ _ HPM MF3 ltac:(cbn [w_r]; lia) PB).
    - iv16; iv16_in PB; rewrite (arm_CODELENS_after (ca_flush v) (mkW s c r) s c r (codelens_while_done 321 (mkW s c r) Hge)
                 ltac:(rewrite Hm; unfold CODELENS, BAD; lia)) in PB |- *.
      destruct (icl_end v C RNG FP (HP v RNG) HPmf ITC' LENH (mkW s c r) M s c r R1 M1 HE1 HPM PI PB)
        as (R3 & M3 & pc3 & MS3 & POST & HP3).
      exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS3)|].
      split; [exact POST | exact HP3].
  Qed.
End Arm.
End FXG.
