From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms
  Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArms6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Stored.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_TabR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cp1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CpA2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_St1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_St2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StA1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import IvA.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac mfw := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEAN_w; [lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

Lemma st_chk : forall h, 0 <= h ->
  (Z.land h 65535 =? Z.lxor (Z.shiftr h 16) 65535) = (Z.lxor (h / 2 ^ 16) (h mod 2 ^ 16) =? 65535).
Proof.
  intros h Hh.
  change 65535 with (Z.ones 16) at 1. rewrite Z.land_ones by lia. change (Z.ones 16) with 65535.
  rewrite Z.shiftr_div_pow2 by lia.
  set (hi := h / 2 ^ 16). set (lo := h mod 2 ^ 16).
  destruct (Z.eqb_spec lo (Z.lxor hi 65535)) as [E|N]; destruct (Z.eqb_spec (Z.lxor hi lo) 65535) as [E'|N'];
    try reflexivity; exfalso.
  - apply N'. rewrite E. rewrite <- Z.lxor_assoc. rewrite Z.lxor_nilpotent. rewrite Z.lxor_0_l. reflexivity.
  - apply N. rewrite <- E'. rewrite <- Z.lxor_assoc. rewrite Z.lxor_nilpotent. rewrite Z.lxor_0_l. reflexivity.
Qed.
Lemma st_len : forall h, 0 <= h -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 h) 65535 = h mod 2 ^ 16.
Proof.
  intros h Hh. rewrite wrap32_mod. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  apply InflateInvRun.mod_pow2_le. lia.
Qed.

Section StArm.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMcF6a.asan_memcpy_run6aM.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  Lemma rga_of_inv : forall s c r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.CINV NI NO c -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r).
  Proof using.
    intros s c r RI CI N4. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_cinv CI.
    unfold RGA. cbv zeta. cbn [w_s w_c w_r].
    refine (conj N4 (conj Rhv0 (conj Rnh (conj Rbits (conj Rhold (conj _ (conj _ Cinb))))))); lia.
  Qed.

  Lemma stored_BA : forall s c r1 n0 R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.STORED -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.CINV NI NO c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_StA1a.sse v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_St1a.ist_X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_StA1a.SD.stored_B (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1)) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_StA1a.SD.stored_B (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1)) M'.
  Proof using C FP AMEMCPY.
    intros s c r1 n0 R M Hm RI CI HM HX HE C512.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                                & AmZ & HI0 & I47 & HNI0 & AmI).
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (DZF : ZP + 112 <= FA \/ FA + 544 <= ZP) by lia.
    assert (Rf : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as Rs. pose proof (ia_fpSs v RNG FP C) as Rsh.
    pose proof (ia_fpZ v RNG FP) as Rz. pose proof (ia_fpZs v RNG FP C) as Rzsh.
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _).
    let hide H := (let T := type of H in change (mhd T) in H) in hide DS6; hide DZF6; hide DSF; hide DZF; hide DZS.
    destruct HE as (HF & G13 & G12 & G23 & G7 & RG & B32). cbn [w_r] in G13, G12, G23, G7, B32.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof RI as RI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI0.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_flush v C) as Hfl.
    assert (Hput : 0 <= ir_put r1 <= NO) by lia.
    pose proof (ia_fs v _ _ 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 368 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    pose proof (ia_fs v _ _ 520 _ HM ltac:(unfold ia_fslots; ia_inl)) as C520.
    assert (C264 : cell s6a_segs M (FA + 264) 8 (ir_ret r1 mod 2 ^ 64)).
    { apply (cell_mod s6a_segs M _ 8 (ir_ret r1)); [exact (la_retc _ _ _ HM) |].
      change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
    assert (Hret : 0 <= ir_ret r1 mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    assert (W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
      by (intros x Hx; apply (la_map_Z _ _ _ HM); lia).
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros x Hx; apply (la_map_S _ _ _ HM); lia).
    assert (W108 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None)
      by (intros x Hx; apply (la_map_S _ _ _ HM); lia).
    assert (W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> M x <> None)
      by (intros x Hx; apply (la_map_f _ _ _ HM); lia).
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    unfold SD.stored_B. cbn [w_s w_c w_r]. rewrite st_chk by lia. rewrite st_len by lia.
    destruct (Z.eqb_spec (Z.lxor (ir_hold r1 / 2 ^ 16) (ir_hold r1 mod 2 ^ 16)) 65535) as [EQ|NE]; cbn [negb].
    - set (L := ir_hold r1 mod 2 ^ 16).
      assert (HL : 0 <= L < 65536) by (subst L; apply Z.mod_pos_bound; lia).
      set (s2 := iset_mode (iset_length s L) COPY_).
      set (r2 := irset_bits (irset_hold r1 0) 0).
      pose proof (lmemA_upd_length v (mkW s c (irset_next r1 n0)) M L C HM ltac:(cbn [w_r ir_put irset_next]; lia))
        as K1.
      cbn [wset_s w_s w_c w_r] in K1.
      pose proof (lmemA_upd_mode v (mkW (iset_length s L) c (irset_next r1 n0)) _ COPY_ C K1
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
      cbn [wset_s w_s w_c w_r] in K2.
      pose proof (lmemA_next v (mkW s2 c (irset_next r1 n0)) r2 _ C K2 eq_refl eq_refl eq_refl eq_refl
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as K3.
      cbn [wset_r w_s w_c w_r] in K3.
      change (I0 + ir_next r2) with (I0 + ir_next r1) in K3.
      set (M2 := wbytes (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 L)) (zw (S + 8)) (Z_to_le_bytes 4 COPY_))
                        (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in K3.
      assert (HX2 : LXA v (mkW s2 c r2)).
      { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r1 _ c r2 HXu); subst s2 r2;
          cbn [is_mode iset_mode iset_length is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret irset_bits
               irset_hold];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret | exact Xmsg | unfold STORED, HEAD; discriminate
                   | unfold STORED, BAD; discriminate | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, COPY_, SYNC; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, COPY_, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (SB2 : same_blocksA s s2) by (subst s2; split; [reflexivity | split; reflexivity]).
      assert (MFN2 : MFRAMEAN v (ir_put r1) (ir_put r2) M M2).
      { subst M2 r2. cbn [ir_put irset_bits irset_hold].
        eapply MFRAMEAN_trans; [| mfw]. eapply MFRAMEAN_trans; [| mfw]. mfw. }
      destruct (Z.eqb_spec (ca_flush v) Z_TREES) as [F6|F6].
      +

        assert (F6' : ca_flush v = 6) by (rewrite F6; reflexivity).
        pose proof (ist_okT M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) (ir_have r1) (ca_flush v)
                      (ir_ret r1 mod 2 ^ 64) RNG) as W.
        iaA_feedq W.
        destruct W as (R1 & Ms1 & T23 & T5 & T17 & T26 & Tfr).
        unfold st_okT_mem, st_ok_mem in Ms1. replace (BAD + -15) with COPY_ in Ms1 by (unfold COPY_, BAD; reflexivity).
        pose proof (lmemA_next v (mkW s2 c r2) r2 M2 C K3 eq_refl eq_refl eq_refl eq_refl
                      ltac:(cbn [w_r]; subst r2; cbn [ir_put irset_bits irset_hold]; lia)) as K4.
        cbn [wset_r w_s w_c w_r] in K4.
        change (I0 + ir_next r2) with (I0 + ir_next r1) in K4.
        set (M3 := wbytes M2 (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in K4.
        assert (MFN3 : MFRAMEAN v (ir_put r1) (ir_put r2) M M3) by (subst M3; eapply MFRAMEAN_trans; [exact MFN2 | mfw]).
        exists R1, M3, pca_leave. split; [exact Ms1|].
        split.
        * cbn [arm_postA]. split; [reflexivity|]. split.
          -- unfold loop_postA. split; [exists (ir_ret r2); exact K4|]. split; [exact HX2|].
             split; [exact SB2|].
             unfold LREGA_leave. split; [apply LFIXLA_of_n15; unfold LFIXAn15; iaA_keepr; repeat split; assumption|].
             split.
             ++ unfold LVARSA. subst r2. cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold].
                split; [exact T17|]. split; [exact T23 | exact T5].
             ++ subst r2. cbn [w_r ir_ret irset_bits irset_hold]. rewrite T26. apply zw_neg_mod.
          -- cbn [w_r]. exact (MFRAMEAN_of v _ _ _ _ MFN3).
        * cbn [res_frameN w_r]. exact MFN3.
      +
        assert (F6' : ca_flush v <> 6) by (intros E; apply F6; rewrite E; reflexivity).
        pose proof (ist_okC M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) (ir_have r1) (ca_flush v)
                      (ir_ret r1 mod 2 ^ 64) RNG) as W.
        iaA_feedq W.
        destruct W as (R1 & Ms1 & U23 & U5 & U17 & U15 & Ufr).
        unfold st_ok_mem in Ms1. replace (BAD + -15) with COPY_ in Ms1 by (unfold COPY_, BAD; reflexivity).
        assert (HF1 : LFIXA v R1).
        { apply LFIXA_of_n15; [unfold LFIXAn15; iaA_keepr; repeat split; assumption | exact U15]. }
        assert (HV1 : LVARSA v (mkW s2 c r2) R1).
        { unfold LVARSA. subst r2. cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold].
          split; [exact U17|]. split; [exact U23 | exact U5]. }
        assert (RI2 : RINV NI NO r2).
        { subst r2. unfold RINV in *.
          cbn [ir_next ir_have ir_put ir_left ir_in ir_out ir_bits ir_hold irset_bits irset_hold].
          change (2 ^ 0) with 1. lia. }
        assert (C512' : cell s6a_segs M2 (FA + 512) 8 (Z.shiftr (S + 108) 3)).
        { subst M2. pose proof DSF as DSF'. unfold mhd in DSF'.
          apply cell_write_other;
            [| lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia].
          apply cell_write_other;
            [| lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia].
          apply cell_write_other; [exact C512 | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                  | rewrite length_Z_to_le_bytes; lia]. }
        destruct (copyu_coreA v C RNG FP AMEMCPY s2 c r2 R1 M2 ltac:(subst s2; destruct s; reflexivity)
                    ltac:(subst s2 L; destruct s; cbn; lia)
                    RI2 CI K3 HX2 HF1 HV1 C512'
                    ltac:(subst r2; cbn [ir_next irset_bits irset_hold]; exact (proj1 RG)))
          as (R' & M' & pc' & Ms2 & HPOST & HRF).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        split.
        * exact (cpa_postA_chain v (mkW s c r1) (mkW s2 c r2) M M2 _ R' M' pc' HPOST SB2 (MFRAMEAN_of v _ _ _ _ MFN2)).
        * exact (res_frameN_chain v (mkW s c r1) (mkW s2 c r2) M M2 _ M' HRF MFN2).
    -
      pose proof (ist_bad M R FA S ZP (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) (ir_have r1) (ca_flush v)
                    (ir_ret r1 mod 2 ^ 64) RNG) as W.
      iaA_feedq W.
      destruct W as (R1 & Ms1 & B5 & B17 & B15 & Bfr).
      unfold st_bad_mem in Ms1.
      pose proof (lmemA_msg v (mkW s c (irset_next r1 n0)) _ MSG_invalid_stored_block_lengths IA_MSG_SB C HM
                    ltac:(cbn [w_r ir_put irset_next]; lia)
                    ltac:(right; vm_compute; repeat (first [left; reflexivity | right]))) as K1.
      cbn [wset_c w_s w_c w_r] in K1.
      pose proof (lmemA_upd_mode v (mkW s (icset_msg c MSG_invalid_stored_block_lengths) (irset_next r1 n0)) _ BAD C K1
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
      cbn [wset_s w_s w_c w_r] in K2.
      pose proof (lmemA_next v (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_stored_block_lengths) (irset_next r1 n0))
                    r1 _ C K2 eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r ir_put irset_next]; lia)) as K3.
      cbn [wset_r w_s w_c w_r] in K3.
      assert (HX1 : LXA v (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_stored_block_lengths) r1)).
      { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r1 _ _ r1 HXu);
          cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_mode ic_msg icset_msg];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret
                   | lazymatch goal with |- (-1 <= _ <= 27) => unfold MSG_invalid_stored_block_lengths; lia end
                   | unfold STORED, HEAD; discriminate | unfold STORED, BAD; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, BAD, SYNC; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, BAD, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF1 : LFIXA v R1).
      { apply LFIXA_of_n15; [unfold LFIXAn15; iaA_keepr; repeat split; assumption | exact B15]. }
      destruct (ia_head_entryN v C RNG (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_stored_block_lengths) r1)
                  R1 _ FP K3 HX1 HF1
                  ltac:(cbn [w_r]; exact B17)
                  ltac:(cbn [w_r]; iaA_keepr; exact G23)
                  ltac:(cbn [w_r]; exact B5)
                  ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia)
                  ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
        as (R2 & M2 & Ms2 & HE2 & MF2).
      assert (MFN : MFRAMEAN v (ir_put r1) (ir_put r1) M M2).
      { eapply MFRAMEAN_trans; [| exact MF2].
        eapply MFRAMEAN_trans; [| mfw]. eapply MFRAMEAN_trans; [| mfw]. mfw. }
      exists R2, M2, (pca_arm (is_mode (iset_mode s BAD))).
      split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      split.
      + cbn [arm_postA w_s w_r]. split; [reflexivity|]. split; [exact HE2|].
        split; [split; [reflexivity | split; reflexivity]|]. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN w_r]. exact MFN.
  Qed.

  Lemma stored_coreA : forall s c r R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.STORED -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.CINV NI NO c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.STORED)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_STORED OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_STORED OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) M'.
  Proof using C FP AMEMCPY.
    intros s c r R M Hm RI CI HM HX HF HV C512 N4.
    pose proof RI as RI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    destruct (ist_nb v C RNG FP s c r R M HM HF HV (rga_of_inv s c r RI CI N4))
      as (R1 & r1 & [(HN & Ms1 & HE1) | (HN & Ms1 & LR1)] & Ep & Eo & Er & Ei & El).
    - iv16; rewrite (SD.arm_STORED_run (ca_flush v) s c r s c r1 HN).
      pose proof HE1 as (_ & _ & _ & _ & _ & RG1 & _).
      pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & _). cbn [w_s w_c w_r] in Rn1, Rh1, Rnh1, Rb1, Rhold1.
      assert (RI1 : RINV NI NO r1) by (unfold RINV; repeat split; lia).
      pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl
                    ltac:(cbn [w_r ir_put irset_next]; exact Ep) ltac:(cbn [w_r ir_out irset_next]; exact Eo)
                    ltac:(cbn [w_r ir_ret irset_next]; exact Er) ltac:(cbn [w_r ir_left irset_next]; exact El)) as HM1.
      cbn [wset_r] in HM1.
      pose proof (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) as HX1. cbn [wset_r] in HX1.
      destruct (stored_BA s c r1 (ir_next r) R1 M Hm RI1 CI HM1 HX1 HE1 C512) as (R' & M' & pc' & Ms2 & HPOST & HRF).
      exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      split.
      + apply (cpa_postA_chain v (mkW s c r) (mkW s c r1) M M _ R' M' pc' HPOST (same_blocksA_refl s)).
        cbn [w_r]. rewrite Ep. exact (MFRAMEA_refl v _ M).
      + apply (res_frameN_chain v (mkW s c r) (mkW s c r1) M M _ M' HRF). cbn [w_r]. rewrite Ep.
        exact (MFRAMEAN_refl v _ M).
    - iv16; rewrite (SD.arm_STORED_leave (ca_flush v) s c r _ HN).
      pose proof (lmemA_next v (mkW s c r) r1 M C HM Ep Eo Er El Hput) as HM1.
      cbn [wset_r w_s w_c w_r] in HM1.
      pose proof (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) as HX1. cbn [wset_r] in HX1.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                                  & AmZ & HI0 & I47 & HNI0 & AmI).
      pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M (wbytes M (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))))
        by mfw.
      exists R1, (wbytes M (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))), pca_leave. split; [exact Ms1|].
      split.
      + cbn [arm_postA]. split; [reflexivity|]. split.
        * unfold loop_postA. split; [exists (ir_ret r1); destruct r1; exact HM1|]. split; [exact HX1|].
          split; [exact (same_blocksA_refl s) | exact LR1].
        * cbn [w_r]. rewrite Ep. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN w_r]. rewrite Ep. exact MFN.
  Qed.
End StArm.

Section Arms.
  Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMcF6a.asan_memcpy_run6aM.

  Theorem stored_armA_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.arm_stmtA_LN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.STORED.
  Proof using AMEMCPY.
    intros v RNG w R M NPw C FP Hm HE HP. pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
    destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.arm_for ivar_16 (ca_flush v) STORED) with (arm_STORED ivar_16 (ca_flush v)).
    pose proof HP as HP0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv HP0.
    destruct HE as (HM & HX & HF & HV & C512).
    exact (stored_coreA v C RNG FP AMEMCPY s c r R M Hm RI CI HM HX HF HV C512 N4).
  Qed.

  Theorem stored_armA_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtAN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.STORED.
  Proof using AMEMCPY. exact (arm_stmtAN_of_LN STORED stored_armA_L). Qed.

  Theorem stored_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.STORED.
  Proof. exact (InflArmN6a.arm_stmtA_of_N STORED stored_armA_N). Qed.
End Arms.
End FXG.
