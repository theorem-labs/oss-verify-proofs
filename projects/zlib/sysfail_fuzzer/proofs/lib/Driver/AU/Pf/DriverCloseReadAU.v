(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzCloseM GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafKeepAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCloseFullSAU GzCloseCalleeSAU GzCloseCallee2SAU ZliftSKitA GzFreeStepSAU GzOpenSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCloseKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Lemma gzrepA_fieldsAU : forall dr ir (m : mem) (L : N -> option ablk3) p g, GzLeafStateAU.gzrepA dr ir m L p g ->
  exists pa ma ia oa : Z,
    rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
    /\ rw_cells psegsAUS m (p + 28) [C4 (Z_to_bv 64 (gz_fd g))]
    /\ rw_cells psegsAUS m (p + 32) [C8 (Z_to_bv 64 pa)]
    /\ rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
    /\ rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 ia)]
    /\ rw_cells psegsAUS m (p + 56) [C8 (Z_to_bv 64 oa)]
    /\ rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))]
    /\ rw_cells psegsAUS m (p + 128) [C8 (Z_to_bv 64 ma)]
    /\ GzLeafStateAU.gzrestA dr ir m L p g pa ma ia oa
    /\ GzStateBlkA.blk_isA L (gz_self g) p 248 /\ gz_ranges g /\ GzStateBlkA.gz_apartA L g p
    /\ (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
    /\ gz_blkA m p.
Proof.
  intros dr ir m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP & GB).
  exists pa, ma, ia, oa.
  unfold GzStateP.gz_cells in CL.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m p
           [GzStateP.c4 (gz_have g); CB 4 pad1;
            GzStateP.c8 (if GzStateP.gz_next_live g then oa + gz_next g else nx); GzStateP.c8 (gz_pos g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + Z.of_nat (4 + (4 + (8 + (8 + 0))))) with (p + 24) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 24)
           [GzStateP.c4 (gz_mode g); GzStateP.c4 (gz_fd g); GzStateP.c8 pa; GzStateP.c4 (gz_size g)] _)) in CL.
  destruct CL as [C24 CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 24 + Z.of_nat (4 + (4 + (8 + (4 + 0))))) with (p + 44) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 44) [GzStateP.c4 (gz_want g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 44 + Z.of_nat (4 + 0)) with (p + 48) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 48) [GzStateP.c8 ia; GzStateP.c8 oa] _)) in CL.
  destruct CL as [C48 CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 48 + Z.of_nat (8 + (8 + 0))) with (p + 64) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 64)
           [GzStateP.c4 (gz_direct g); GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk);
            GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw); GzStateP.c4 (gz_again g);
            GzStateP.c8 (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st);
            GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef); GzStateP.c4 (gz_past g);
            GzStateP.c4 (gz_level g); GzStateP.c4 (gz_strategy g);
            GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs);
            GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn); GzStateP.c8 (gz_skip g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 64 + Z.of_nat (4 + (4 + (4 + (4 + (8 + (4 + (4 + (4 + (4 + (4 + (4 + (8 + 0)))))))))))))
    with (p + 120) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 120) [GzStateP.c4 (gz_err g)] _)) in CL.
  destruct CL as [C120 CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 120 + Z.of_nat (4 + 0)) with (p + 124) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 124) [CB 4 pad2] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in CL.
  replace (p + 124 + Z.of_nat (4 + 0)) with (p + 128) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 128) [GzStateP.c8 ma] _)) in CL.
  destruct CL as [C128 _].
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 24) [GzStateP.c4 (gz_mode g)]
                  [GzStateP.c4 (gz_fd g); GzStateP.c8 pa; GzStateP.c4 (gz_size g)])) in C24.
  destruct C24 as [CMD C24]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in C24.
  replace (p + 24 + Z.of_nat (4 + 0)) with (p + 28) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 28) [GzStateP.c4 (gz_fd g)]
                  [GzStateP.c8 pa; GzStateP.c4 (gz_size g)])) in C24.
  destruct C24 as [CFD C24]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in C24.
  replace (p + 28 + Z.of_nat (4 + 0)) with (p + 32) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 32) [GzStateP.c8 pa] [GzStateP.c4 (gz_size g)])) in C24.
  destruct C24 as [CPA C24]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in C24.
  replace (p + 32 + Z.of_nat (8 + 0)) with (p + 40) in C24 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 48) [GzStateP.c8 ia] [GzStateP.c8 oa])) in C48.
  destruct C48 as [CIA C48]. cbn [cells_size csize GzStateP.c4 GzStateP.c8] in C48.
  replace (p + 48 + Z.of_nat (8 + 0)) with (p + 56) in C48 by lia.
  exact (conj CMD (conj CFD (conj CPA (conj C24 (conj CIA (conj C48 (conj C120 (conj C128
           (conj RS (conj BS (conj RG (conj AP (conj BF GB))))))))))))).
Qed.

 
Lemma bmapA_lookupAU : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N) (k : ablk3),
  LibBlkMapA.bmapA bl LBL b = Some k -> ZHooksD.blk_lookup b bl <> None.
Proof.
  induction bl as [| [b' e] bl IH]; intros [| k0 LBL] b k H; cbn in H; try discriminate H.
  cbn [ZHooksD.blk_lookup]. destruct (b' =? b)%N; [discriminate | exact (IH _ _ _ H)].
Qed.

 


 
Local Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Local Ltac sv_setup p AL SZ FPS SV ESV :=
  let N31 := fresh "N31" in
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  set (SV := Z.shiftr p 3 + SHB) in *;
  assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity; clearbody SV.

 
Local Lemma res_wordA : forall r err, (r = 0 \/ r = -1) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  Z_to_bv 64 (Z.lor ((Z.b2z (r mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
                    (Z.land ((Z.b2z (0 <? (err + 5) mod 18446744073709551616) + -1) mod 18446744073709551616)
                            18446744073709551611))
  = Z_to_bv 64 (GzCloseKitP.gzr_res_z r err).
Proof.
  intros r err Hr He. unfold GzCloseKitP.gzr_res_z. apply bv_eq. rewrite !Z_to_bv_unsigned. destruct Hr as [-> | ->].
  - destruct (Z.eqb_spec err (-5)) as [E | Ne]; [subst err; reflexivity|].
    assert (P : 0 < (err + 5) mod 18446744073709551616).
    { destruct (Z_lt_dec (err + 5) 0).
      - rewrite <- (Z.mod_add (err + 5) 1 18446744073709551616) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    replace (0 <? (err + 5) mod 18446744073709551616) with true by (symmetry; apply Z.ltb_lt; exact P).
    reflexivity.
  - destruct (0 <? (err + 5) mod 18446744073709551616); reflexivity.
Qed.

 
Local Lemma land7_al8AU : forall a, 0 <= a -> a mod 8 = 0 -> Z.land a 7 = 0.
Proof.
  intros a H0 H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H.
Qed.

 
Definition gzr_maskAU (err : Z) : Z := if err =? -5 then -5 else 0.



Local Ltac mask_eqAU :=
  unfold gzr_maskAU;
  repeat match goal with
  | |- context [Z.eqb ?a ?b] => let E := fresh "E" in destruct (Z.eqb_spec a b) as [E | E]
  | |- context [Z.ltb ?a ?b] => let E := fresh "E" in destruct (Z.ltb_spec a b) as [E | E]
  end;
  try (exfalso; Z.div_mod_to_equations; lia);
  try (subst; apply bv_eq; vm_compute; reflexivity);
  apply bv_eq; vm_compute; reflexivity.

Section GzCloseRMachAU.
  Context {rc : runConstT}.

   
  Lemma gzr_m_gerrAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> - 2 ^ 31 <= err < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 err)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xdc)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 SHB)
               (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 (Z_to_bv 64 err) s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 SHB) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xb4)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p err Hp Hp2 He C120 MI FIMG (AL & SZ & RV) (FP & FPS) K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small err) by lia || idtac. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma gzr_m_pathAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p pa : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB ->
    rw_cells psegsAUS m (p + 32) [C8 (Z_to_bv 64 pa)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a1' : word, evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xf8)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 pa) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ABase.AFREE_SYM) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xdc)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p pa Hp Hp2 HS1 CPA MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. zstep. vsh p 32 SV ESV. shz_rd SZ 4. zstep. zstep. if_false.
    zstep. zstep.
    apply K.
  Qed.

   
  Lemma gzr_m_closeAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p fd err : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB -> - 2 ^ 31 <= fd < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 28) [C4 (Z_to_bv 64 fd)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a1' : word, evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x124)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 fd) a1' a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (gzr_maskAU err)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_tramp_sys_close) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 err) s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xf8)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p fd err Hp Hp2 HS1 Hfd He CFD MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. zstep. vsh p 28 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. zstep. rewrite (sx32_small fd) by lia || idtac. zstep. zstep. zstep. zstep.
     
    replace (Z_to_bv 64 (Z.land (bv_swrap 32 (Z.b2z (0 <? (err + 5) mod 18446744073709551616) + -1) mod 18446744073709551616)
                         18446744073709551611))
      with (Z_to_bv 64 (gzr_maskAU err)) by mask_eqAU.
    apply K.
  Qed.

   
  Lemma gzr_m_selfAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x130)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) a0
               (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ABase.AFREE_SYM) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x124)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p FIMG K.
     
    zstep. zstep. zstep.
    exact K.
  Qed.

  

  Lemma gzr_m_retAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp s0 s1 s2 : word)
      (rac t0 t1 t2 s0c a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo r err : Z),
    (r = 0 \/ r = -1) -> - 2 ^ 31 <= err < 2 ^ 31 ->
    rw_cells psegsAUS m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegsAUS m lo (bv_unsigned sp + -32) ->
    lo + 32 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall a0' a1' : word, a0' = Z_to_bv 64 (GzCloseKitP.gzr_res_z r err) -> stk psegsAUS m lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR rac (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0c (Z_to_bv 64 r) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (gzr_maskAU err)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x130)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp s0 s1 s2 rac t0 t1 t2 s0c a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
      t6 F fc m lo r err Hr He FR ST LO LOA SPHI FSTK FIMG K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by lia; lia).
     
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
    eapply K; [| exact ST].
    unfold GzCloseKitP.gzr_res_z. destruct Hr as [-> | ->]; mask_eqAU.
  Qed.

   
  Lemma gzr_m_outAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p oa : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB ->
    rw_cells psegsAUS m (p + 56) [C8 (Z_to_bv 64 oa)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a1' : word, evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x98)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 oa) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ABase.AFREE_SYM) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x7c)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p oa Hp Hp2 HS1 COA MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    zstep. zstep. zstep. vsh p 56 SV ESV. shz_rd SZ 7. zstep. zstep. if_false.
    zstep. zstep.
    apply K.
  Qed.

   
  Lemma gzr_m_inAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ia : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> s1 = Z_to_bv 64 SHB ->
    rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 ia)] ->
    mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (forall a1' : word, evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xb4)) sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 ia) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ABase.AFREE_SYM) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x98)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m p ia Hp Hp2 HS1 CIA MI FIMG (AL & SZ & RV) (FP & FPS) K.
    subst s1. pose proof (@ATOP_lo rc) as ALO.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    zstep. zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
    zstep. zstep.
    apply K.
  Qed.

  

  Lemma gzr_m_entryAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p sz : Z),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> 0 <= sz < 2 ^ 32 ->
    rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 GZ_READ)] -> rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 sz)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p) ->
    (forall (m1 : mem) (a0' a1' a2' : word),
       munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
       stk psegsAUS m1 lo (bv_unsigned sp - 32) ->
       rw_cells psegsAUS m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
       (sz <> 0 ->
        evtF psegsAUS RNG Q
          (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x7c)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                   (Z_to_bv 64 p) (Z_to_bv 64 SHB) (Z_to_bv 64 (p + 136)) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                   s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 AddrAUS.f_inflateEnd) fc None m1 (seg_rom psegsAUS)))
       /\ (sz = 0 ->
           evtF psegsAUS RNG Q
             (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 SHB) a0' a1'
                      a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xb4)) fc None m1 (seg_rom psegsAUS)))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclose_r) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m lo p sz Ha0 Hp Hp2 Hsz CMD CSZ MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 32).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    sv_setup p AL SZ FPS SV ESV.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    unfold GZ_READ in CMD.
     
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
     
    zstep. rewrite (land7_al8AU p ltac:(lia) AL). zstep. brF_f B0. clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. rewrite sx32_small by lia. zstep. zstep. zstep. brF_f B0. clear B0.
     
    zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. if_false.
    zstep.
     
    assert (SXV : exists v, sx32 (Z_to_bv 64 sz) = Z_to_bv 64 v /\ (sz = 0 -> v = 0) /\ (sz <> 0 -> 0 < v < 2 ^ 64)).
    { destruct (Z_lt_dec sz (2 ^ 31)).
      - exists sz. split; [apply sx32_small; lia | lia].
      - exists (sz - 2 ^ 32 + 2 ^ 64). split; [| lia].
        rewrite GzCloseKitP.sx32_big by lia. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
        change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite <- (Z.mod_add (sz - 2 ^ 32) 1 (2 ^ 64)) by lia. f_equal; lia. }
    destruct SXV as (v & SXE & SX0 & SXN). rewrite SXE.
    zstep.
    unfold id in ESV. subst SV.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in ST by lia.
    destruct (Z.eq_dec sz 0) as [Z0 | NZ].
    - subst sz. rewrite (SX0 eq_refl) in *. brF_t B0. clear B0.
      edestruct K as [_ K0]; [exact MU | exact WM | exact MI | | exact FR |].
      + replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in ST by lia. exact ST.
      + exact (K0 eq_refl).
    - pose proof (SXN NZ) as VR. brF_f B0. clear B0.
      zstep. zstep.
      replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in ST by lia.
      exact (proj1 (K _ (Z_to_bv 64 0) _ _ MU WM MI ST FR) NZ).
  Qed.
End GzCloseRMachAU.



Lemma sys_close_eAU : forall (s : SysState.sysS) (e fd r e' : Z) (s' : SysState.sysS),
  SysState.sys_close s e fd = (r, e', s') ->
  SysState.sys_close s (bv_unsigned (Z_to_bv 64 e)) fd
  = (r, (if r =? 0 then bv_unsigned (Z_to_bv 64 e) else e'), s')
  /\ Z_to_bv 64 (if r =? 0 then bv_unsigned (Z_to_bv 64 e) else e') = Z_to_bv 64 e'.
Proof.
  intros s e fd r e' s' H. unfold SysState.sys_close in *.
  destruct (SysState.tick s SysState.K_CLOSE) as [en s1].
  destruct (SysState.desc_of s1 fd) as [dd |].
  - destruct (SysState.entry_class SysState.K_CLOSE en =? 1); cbv beta iota zeta in H; injection H as <- <- <-.
    + split; reflexivity.
    + split; [reflexivity|]. replace (0 =? 0) with true by reflexivity. apply Z_to_bv_bv_unsigned.
  - cbv beta iota zeta in H. injection H as <- <- <-. split; reflexivity.
Qed.

 
Lemma nodup_app_neqAU : forall (l1 l2 : list N) (x y : N), stdpp.base.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  induction l1 as [| a l1 IH]; intros l2 x y ND H1 H2 E; [destruct H1|].
  cbn [app] in ND. pose proof (GzCloseKitP.nodup_cons_notin _ _ ND) as NA.
  destruct H1 as [Ha | H1].
  - apply NA. apply in_or_app. right. rewrite Ha, E. exact H2.
  - inversion ND as [| a' l' Ha' ND']. exact (IH l2 x y ND' H1 H2 E).
Qed.

Lemma nodup_app_rAU : forall (l1 l2 : list N), stdpp.base.NoDup (l1 ++ l2) -> stdpp.base.NoDup l2.
Proof.
  induction l1 as [| a l1 IH]; intros l2 ND; [exact ND|].
  cbn [app] in ND. inversion ND as [| a' l' Ha' ND']. exact (IH l2 ND').
Qed.

Section GzCloseRWalkAU.
  Context {rc : runConstT}.
   
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_fpA : Z -> Prop.
   
  #[local] Abbreviation sys_preA := (TrampSysStmt.sys_pre psegsAUS AddrAUS.d_fabsent).
  #[local] Abbreviation errno_preA := (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent).
  #[local] Abbreviation sys_cellsA := (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent).
  #[local] Abbreviation errno_addrA := (fun tp : word => errno_addr tp).
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable GZCLOSE_DEPTH_SAU : Z.
  Variable LOCPS : Z.
   
  Variables (FREE_DEPTH_SAU IEND_DEPTH_SAU GZERRN_DEPTH_SAU : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

   
   
   
  Hypothesis HFREE : @GzCloseCalleeSAU.free_spec_zSAU_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
    sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV FREE_DEPTH_SAU.
  Hypothesis HIEND : @GzCloseCallee2SAU.iend_gz_spec_zSAU_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
    sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_infrep IEND_DEPTH_SAU.
  Hypothesis HGERR : @GzCloseCallee2SAU.gz_error_null_spec_zSAU_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
    errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV GZERRN_DEPTH_SAU.
  Hypothesis HCLOSE : TrampSysStmtSAU.tramp_sys_closeSAU_stmt.
   
  Hypothesis HD_FREE : 0 < FREE_DEPTH_SAU /\ FREE_DEPTH_SAU mod 8 = 0 /\ FREE_DEPTH_SAU + 32 <= GZCLOSE_DEPTH_SAU.
  Hypothesis HD_IEND : 0 < IEND_DEPTH_SAU /\ IEND_DEPTH_SAU mod 8 = 0 /\ IEND_DEPTH_SAU + 32 <= GZCLOSE_DEPTH_SAU.
  Hypothesis HD_GZERRN : 0 < GZERRN_DEPTH_SAU /\ GZERRN_DEPTH_SAU mod 8 = 0 /\ GZERRN_DEPTH_SAU + 32 <= GZCLOSE_DEPTH_SAU.
  Hypothesis HD_CLOSE : 16 + 32 <= GZCLOSE_DEPTH_SAU.
  

  Hypothesis H_ROWS : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; AddrAUS.f_gzclose_r + 0x98] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAUS.f_gzclose_r + 0xb4] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAUS.f_gzclose_r + 0xf8] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAUS.f_gzclose_r + 0x130] (ABase.al_U L).
  

  Hypothesis RHINV_BUFSA : forall (m : mem) (L : N -> option ablk3) p g, gz_rhinv m L p g -> gz_size g <> 0 ->
    (exists bi si, gz_in g = Some (bi, si)) /\ (exists bo so, gz_out g = Some (bo, so))
    /\ exists z s, gz_strm g = GzInf z s /\ Inflate.inflateStateCheck s = false.

   
   
   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Lemma gzr_sys_preAU : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Proof. unfold GzCallAU.GZA_SYS_PRE. intros D m s sp tp lo (H1 & H2 & H3 & _). exact (conj H1 (conj H2 H3)). Qed.
  Lemma gzr_errno_cellAU : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Proof. unfold GzCallAU.GZA_ERRNO_CELL. intros D m sp tp errv (H1 & _). exact H1. Qed.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
   
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
  Lemma gzr_infrep_frameAU : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  Proof. exact (GzLeafKeepAU.gz_infrep_frame_of_keepA gz_infrep FIK). Qed.
   
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis W_LOCALE : @GzCallAU.GZA_LOCALE_WR rc psegsAUS AHEAPS RATPA.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
   
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis P_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis P_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis Z_ERRNO : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis A_SHIFT : @GzCallAU.GZA_APRES_SHIFT rc apresS.
  Hypothesis S_BLOCKS : GzCallAU.GZA_SCHED_BLOCKS sched_rep.
  

  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : @GzCallAU.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_OFFSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
   
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis A_OFFX : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_OFFL : GzCallAU.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
   
  Hypothesis A_BLKEQ : GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS.

   
   
   
  Hypothesis H_SYS_POST : forall (D T : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d d' : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)) (s' : SysState.sysS) (e' : Z),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch W m m' -> wmono psegsAUS m m' ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                      \/ ((exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
                              /\ LibBlkMapA.ab3_addr k <= fst iv
                              /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                          /\ (forall a, fst iv <= a < snd iv -> X a))
                      \/ (fst iv < snd iv /\ forall a, fst iv <= a < snd iv -> sys_fpA a)
                      \/ (errno_addrA tp <= fst iv /\ snd iv <= errno_addrA tp + 4)) W ->
    mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    sys_cellsA m' s' -> rw_cells psegsAUS m' (errno_addrA tp) [C4 (Z_to_bv 64 e')] ->
    DslZlibS.zt_sys (DState.d_t d') = s' -> DslZlibS.zt_errno (DState.d_t d') = e' ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_blocks d' = DState.d_blocks d ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    call_postA D sp tp L RNG LB LBL FK X lo m st d' m' LBL fc B RNG.
  Hypothesis H_SYS_FP : forall a : Z,
    TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent -> sys_fpA a.
  Hypothesis H_XSYS : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock)
      (a : Z),
    AHEAPS L RNG s LBs m -> In b LBs -> ABase.ab_addr b <= a < ABase.ab_addr b + ABase.ab_size b ->
    ~ (sys_fpA a \/ errno_addr (Z_to_bv 64 RATPA) <= a < errno_addr (Z_to_bv 64 RATPA) + 4).
  Hypothesis H_ERRNO_AMEM : amem_rng (errno_addr (Z_to_bv 64 RATPA)) 4.

   
   
   
  #[local] Abbreviation K_frame_post := (@GzCloseKitAU.gzk_frame_postAU rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS atraces_okS aresv_okS L3 W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_APRES).
  #[local] Abbreviation K_first_pre := (@GzCloseKitAU.gzk_first_preAU rc AI sched_rep rauxv_okA rt_cellsS glob_shzS
    atraces_okS aresv_okS W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_LOCALE P_SYS P_ERRNO N_SYS N_ERRNO).
  #[local] Abbreviation K_next_pre := (@GzCloseKitAU.gzk_next_preAU rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS HPF P_SYS P_ERRNO N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO).
  #[local] Abbreviation K_resume := (@GzCloseKitAU.gzk_resumeAU rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO).
  #[local] Abbreviation K_callee_post := (@GzCloseKitAU.gzk_callee_postAU rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L3 W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH
    W_APRES A_TRANS A_SHIFT C_APRES C_ABOVE C_STKSH X_STKSH X_BELOW).
  #[local] Abbreviation K_trans := (@GzCloseKitAU.gzk_transAU rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA rt_cellsS
    glob_shzS A_TRANS A_MONO A_LIST).
  #[local] Abbreviation K_cells_back := (@GzCloseKitAU.gzk_cells_backAU rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS aclientS C_APRES).
  #[local] Abbreviation K_heap_client := (@GzCloseKitAU.gzk_heap_clientAU rc AI sched_fp sys_fpA aclientS C_HEAP A_OFFX).
  #[local] Abbreviation K_frame_back := (@GzCloseKitAU.gzk_frame_backAU rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW).
  #[local] Abbreviation K_weaken := (@GzCloseKitAU.gzk_post_weakenAU rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS A_MONO).
  #[local] Abbreviation K_close_pre := (@GzCloseKitAU.gzk_close_preAU rc AI sched_rep rauxv_okA rt_cellsS glob_shzS
    atraces_okS aresv_okS P_SYS P_ERRNO).
  #[local] Abbreviation K_close_post := (@GzCloseKitAU.gzk_close_postAU rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS atraces_okS aresv_okS H_SYS_POST H_SYS_FP).
  #[local] Abbreviation K_close_frame := (@GzCloseKitAU.gzk_close_frameAU rc AI sched_rep rauxv_okA rt_cellsS glob_shzS
    atraces_okS aresv_okS).
  #[local] Abbreviation K_seq := (@GzCloseKitAU.gzk_seqAU rc RESV).
  #[local] Abbreviation K_run_eq := (@GzCloseKitAU.gzk_run_eqAU rc RESV).
  #[local] Abbreviation K_lift_ghost := (@GzCloseKitAU.gzk_lift_ghostAU rc RESV).

   
  Lemma implMDA_prefixRAU : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
    ExecF.evtF psegsAUS RNG (fun ms' => ImplA.implMDA RNG c s Q ms') ms -> ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. rewrite ZliftSKitA.implMDA_is_implMF.
    eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- ZliftSKitA.implMDA_is_implMF. exact H'.
  Qed.

   
  Lemma gzr_inLBLAU : forall (LB LBL : list ablk3) (FK : list ablock) (k : ablk3),
    In k LBL -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK).
  Proof. intros LB LBL FK k H. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact H. Qed.

   
  Lemma gzr_belowAU : forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock)
      (m : mem) (k : ablk3),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> In k LBL ->
    0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP.
  Proof. intros L RNG s LB LBL FK m k HA Hk. exact (L3 _ _ _ _ _ _ HA (gzr_inLBLAU LB LBL FK k Hk)). Qed.

   
  Lemma gzr_fpAU : forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
      (k : ablk3) (p : Z),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> In k LBL -> LibBlkMapA.ab3_addr k = p ->
    248 <= LibBlkMapA.ab3_size k -> 0 <= p -> gz_fpA RNG p.
  Proof using L4.
    intros L RNG s LB LBL FK m k p HA Hk Ha Hs H0. clear HD_FREE HD_IEND HD_GZERRN HD_CLOSE.
    destruct (L4 _ _ _ _ _ k HA (gzr_inLBLAU LB LBL FK k Hk)) as (R1 & R2).
    rewrite Ha in R1, R2.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size k))).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    apply (fun H => ExecF.rng_sub RNG p (LibBlkMapA.ab3_size k) p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
    exact (conj R1 R2).
  Qed.

   
  Lemma gzr_blk_offAU : forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock)
      (m : mem) (k : ablk3) (a : Z),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> In k LBL ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    ~ GzCallAU.gz_locale_fpA LOCPS (Z_to_bv 64 RATPA) a /\ (forall y, 0 <= y < 2 ^ 47 -> a <> shadow_of y).
  Proof using A_OFFL A_OFFSH.
    intros L RNG s LB LBL FK m k a HA Hk Ha. split.
    - apply (A_OFFL L RNG s _ m (GzCallAU.to_ablockS k) a HA (gzr_inLBLAU LB LBL FK k Hk)).
      unfold GzCallAU.to_ablockS. cbn. unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Ha. exact Ha.
    - intros y Hy E. subst a. exact (A_OFFSH L RNG s _ m k y HA (gzr_inLBLAU LB LBL FK k Hk) Hy Ha).
  Qed.

   
  Lemma gzr_blk_keepAU : forall (L L' : alayout) (RNG RNG' : footprint) (s s' : astateA) (LBs LBs' : list ablock)
      (m m' : mem) (k : ablk3) (p : Z),
    AHEAPS L RNG s LBs m -> AHEAPS L' RNG' s' LBs' m' ->
    In (GzCallAU.to_ablockS k) LBs -> In (GzCallAU.to_ablockS k) LBs' ->
    LibBlkMapA.ab3_addr k = p -> 248 <= LibBlkMapA.ab3_size k -> gz_blkA m p -> gz_blkA m' p.
  Proof.
    intros L L' RNG RNG' s s' LBs LBs' m m' k p HA HA' IN IN' Ha Hs (AL & SZ & RV).
    split; [exact AL|]. split; [| exact RV].
    assert (P0 : 0 <= p) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    apply (GzLeafStateAU.shz0_agreeA psegsAUS m m' p 248 P0 ltac:(lia) SZ).
    intros x Hx.
    exact (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG s LBs m L' RNG' s' LBs' m' (fst (fst k)) (LibBlkMapA.ab3_addr k)
             (LibBlkMapA.ab3_size k) x HA HA' IN IN' ltac:(lia)).
  Qed.

  

  Lemma gzr_stepAU : forall (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z)
      (X : Z -> Prop) (st1 : PStateA) (d1 : DSA) (m1 : mem) (LBL1 : list ablk3) (fc1 : bv 32) (RNG1 : footprint)
      (Dk : Z) (Xk : Z -> Prop) (st2 : PStateA) (d2 : DSA) (m2 : mem) (LBL2 : list ablk3) (fc2 : bv 32)
      (RNG2 : footprint),
    call_preA GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
    call_postA GZCLOSE_DEPTH_SAU sp tp L RNG LB LBL FK X lo m st1 d1 m1 LBL1 fc1 B RNG1 ->
    (forall a, X a -> exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d ->
    0 < Dk -> Dk mod 8 = 0 -> Dk + 32 <= GZCLOSE_DEPTH_SAU ->
    call_postA Dk (Z_to_bv 64 (bv_unsigned sp - 32)) tp L RNG1 LB LBL1 FK Xk lo m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
    (forall a, Xk a -> exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    call_postA GZCLOSE_DEPTH_SAU sp tp L RNG LB LBL FK (fun a => X a \/ Xk a) lo m st2 d2 m2 LBL2 fc2 B RNG2
    /\ (forall (A : Z) (cs : list cell), bv_unsigned sp - 32 <= A -> A + Z.of_nat (cells_size cs) <= bv_unsigned sp ->
          rw_cells psegsAUS m1 A cs -> rw_cells psegsAUS m2 A cs).
  Proof.
    intros L RNG m st d LB LBL FK ra sp tp fc lo B X st1 d1 m1 LBL1 fc1 RNG1 Dk Xk st2 d2 m2 LBL2 fc2 RNG2
      CP PIN INV XH DS DC DA HK0 HK8 HKD POSTk XkH.
    clear HD_FREE HD_IEND HD_GZERRN HD_CLOSE.
    pose proof CP as CPx.
    destruct CPx as [(P1 & _ & _ & _ & P5 & P6 & _ & _ & P9 & _) (Y1 & _ & _ & _ & Y5 & _ & _ & Y8 & Y9 & _)].
    destruct (gzr_sys_preAU _ _ _ _ _ _ P6) as (_ & ST0 & LD).
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as ALO.
    assert (BLW : forall k, In k LBL ->
              0 <= LibBlkMapA.ab3_addr k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hin.
      destruct (L3 _ _ _ _ _ _ P1 (gzr_inLBLAU LB LBL FK k Hin)) as (B0 & _ & B1). split; [exact B0 | exact B1]. }
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (apply GzCloseKitAU.gzk_uskAU; lia).
    assert (XLOC : forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ X a).
    { intros a Ha HX. destruct (XH a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzr_blk_offAU _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    assert (XkFR : forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ Xk a).
    { intros a Ha HX. destruct (XkH a HX) as (k & Hk & Hka). destruct (BLW k Hk). lia. }
    assert (XkSH : forall a, bv_unsigned sp - GZCLOSE_DEPTH_SAU <= a < bv_unsigned sp -> ~ Xk (shadow_of a)).
    { intros a Ha HX. destruct (XkH _ HX) as (k & Hk & Hka).
      exact (proj2 (gzr_blk_offAU _ _ _ _ _ _ _ k _ P1 Hk Hka) a ltac:(lia) eq_refl). }
    destruct (K_resume GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S GzCloseM.GZCLOSE_TICKS_S L RNG RNG1 m st d LB LBL FK
                ra sp tp fc lo B X st1 d1 m1 LBL1 fc1 CP PIN INV XLOC ltac:(lia) DS DC ltac:(lia) ltac:(lia))
      as [CP1 _].
    pose proof (K_callee_post GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S Dk L RNG1 m1 st1 d1 LB LBL1 FK ra sp tp fc1 lo B
                  Xk Xk st2 d2 m2 LBL2 fc2 RNG2 CP1 HK0 HK8 HKD POSTk (fun a H => H) XkFR XkSH) as STEP.
    split; [exact (K_trans GZCLOSE_DEPTH_SAU sp tp L RNG RNG1 RNG2 LB LBL LBL1 LBL2 FK X Xk lo B m m1 m2 st1 st2 d1 d2
                     fc1 fc2 INV STEP)|].
    intros A cs HA1 HA2 RC.
    apply (K_frame_back Dk (Z_to_bv 64 (bv_unsigned sp - 32)) tp L RNG1 RNG2 LB LBL1 LBL2 FK Xk lo B m1 m2 st2 d2 fc2
             A cs POSTk Y1 ltac:(rewrite USK; lia) ltac:(rewrite USK; lia) ltac:(lia)); [| exact RC].
    intros a Ha. apply XkFR. lia.
  Qed.

   
  Lemma gzr_msgblkAU : forall (Lm : N -> option ablk3) (g : gzst) (LBL : list ablk3) (bm : N) (sm : list Z),
    GzStateBlkA.gz_in_heapA Lm g LBL -> gz_msg g = GzMsg bm sm ->
    In bm (gz_blks g) /\ In bm (GzStateBlkA.gz_ownedA g) /\ exists km, Lm bm = Some km /\ In km LBL.
  Proof.
    intros Lm g LBL bm sm (_ & HIN & _) EM.
    assert (IB : In bm (gz_blks g)).
    { unfold gz_blks. rewrite EM. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
      apply in_or_app; left. left. reflexivity. }
    split; [exact IB|]. split.
    - unfold GzStateBlkA.gz_ownedA, gz_blks. rewrite EM. simpl. right.
      apply in_or_app; right. apply in_or_app; right. left. reflexivity.
    - exact (HIN bm IB).
  Qed.

  #[local] Abbreviation postA :=
    (@GzCloseFullSAU.gzclose_post_sA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS GZCLOSE_DEPTH_SAU).
  #[local] Abbreviation zlA := (@ZHooksS.zliftS PStateA aptrA (ModelA.amallocD RESV) ModelA.afreeD).

   
  

   
  Lemma gzr_tailAU : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (L : alayout)
      (RNG : footprint) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
      (lo B : Z)
      (ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 : word) (F3 : bvmap 5 word) (fc3 : bv 32)
      (m4 : mem) (st3 : PStateA) (d3 : DSA) (LBL3 : list ablk3) (X3 : Z -> Prop) (RNG3 : footprint)
      (kS kp : ablk3) (pa ma r e' : Z) (sy' : SysState.sysS) (Fd : list N),
    0 < p -> - 2 ^ 31 <= gz_err g < 2 ^ 31 -> - 2 ^ 31 <= gz_fd g < 2 ^ 31 ->
    call_preA GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
    GzStateBlkA.gz_in_heapA (GzCloseFullSAU.gzc_LA d LBL) g LBL -> GzStateBlkA.gz_apartA (GzCloseFullSAU.gzc_LA d LBL) g p ->
    GzCloseFullSAU.gzc_LA d LBL (gz_self g) = Some kS -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS ->
    In kS LBL ->
    GzCloseFullSAU.gzc_LA d LBL (gz_path_blk g) = Some kp -> LibBlkMapA.ab3_addr kp = pa ->
    SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) = (r, e', sy') ->
    call_postA GZCLOSE_DEPTH_SAU sp tp L RNG LB LBL FK X3 lo m st3 d3 m4 LBL3 fc3 B RNG3 ->
    (forall a, X3 a -> GzStateBlkA.gzfpA (GzCloseFullSAU.gzc_LA d LBL) p g a) ->
    (forall a, X3 a -> exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    GzCloseKitAU.gzk_freed_invAU (GzCloseFullSAU.gzc_LA d LBL) d d3 LBL LBL3 Fd ->
    (forall b, In b Fd -> In b (gz_blks g) /\ b <> gz_self g /\ b <> gz_path_blk g
                          /\ (forall bm sm, gz_msg g = GzMsg bm sm -> b <> bm)) ->
    DState.d_t d3 = DState.d_t d -> DState.d_alloc_n d3 = DState.d_alloc_n d ->
    DState.d_sched32 d3 = DState.d_sched32 d -> DState.d_cfg d3 = DState.d_cfg d ->
    rw_cells psegsAUS m4 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsAUS m4 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ->
    rw_cells psegsAUS m4 (p + 32) [C8 (Z_to_bv 64 pa)] ->
    rw_cells psegsAUS m4 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ->
    rw_cells psegsAUS m4 (p + 128) [C8 (Z_to_bv 64 ma)] ->
    GzLeafStateAU.msg_okA m4 (LibBlkMapA.bmapA (DState.d_blocks d3) LBL3) g ma ->
    gz_blkA m4 p ->
    ImplA.implMDA RNG3 (zlA ZHooksD.G0 (fun hk => GzCloseKitP.gzr_k3 g hk) d3) st3
      (postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo m (GzCloseFullSAU.gzc_LA d LBL) p g B)
      (MS (mkR ra3 (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t03 t13 t23 (Z_to_bv 64 p) (Z_to_bv 64 SHB) a03 a13 a23 a33
               a43 a53 a63 a73 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63)
          F3 (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xb4)) fc3 None m4 (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc L RNG m st d LB LBL FK p g lo B
      ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 fc3 m4 st3 d3 LBL3 X3 RNG3
      kS kp pa ma r e' sy' Fd
      Hp HER HFD CP PIN HIH AP LkS AkS SkS IkS Lkp Akp SC INV3 XF3 XH3 FI3 FdB DT3 DA3 DS3 DC3
      FR4 CFD4 CPA4 C1204 C1284 MSG4 GB4.
    set (Lm := GzCloseFullSAU.gzc_LA d LBL) in *.
    pose proof CP as CPx.
    destruct CPx as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                     (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
    destruct (gzr_sys_preAU _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof HD_GZERRN as (HG0 & HG8 & HGD). pose proof HD_FREE as (HF0 & HF8 & HFD').
    assert (BLW : forall k, In k (LB ++ LBL) ->
              0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
              /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hin.
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      exact (L3 _ _ _ _ _ _ P1 INB). }
    destruct (BLW kS (in_or_app _ _ _ (or_intror IkS))) as (BS0 & BS1 & BS2).
    assert (SB : p + 248 <= ATOP) by lia.
     
    assert (IkS3 : In kS LBL3).
    { destruct FI3 as (_ & FI3b & _). destruct (FI3b kS IkS) as [H | (b & Hb & Hbk)]; [exact H|].
      exfalso. destruct (FdB b Hb) as (Bin & Bns & _). apply Bns.
      destruct HIH as (_ & _ & HINJ).
      exact (HINJ b (gz_self g) kS kS Bin ltac:(unfold gz_blks; left; reflexivity) Hbk LkS eq_refl). }
    pose proof INV3 as INVx.
    destruct INVx as ((FPK3 & MI3 & STK3 & RX3 & AH3 & LR3 & AP3 & SC3 & EC3 & SR3 & KP3 & RT3 & GL3 & SZ3 & SW3)
                      & XP3 & ND3 & IDS3).
    pose proof (gzr_fpAU _ _ _ _ _ _ _ _ p AH3 IkS3 AkS SkS ltac:(lia)) as FP4.
     
    assert (XLOC3 : forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ X3 a).
    { intros a Ha HX. destruct (XH3 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzr_blk_offAU _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
     
    destruct (K_next_pre GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S GZERRN_DEPTH_SAU GzOpenS.GZERROR_TICKS L RNG RNG3 m st d
                LB LBL FK ra (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xdc)) sp tp fc lo B X3 st3 d3 m4 LBL3 fc3
                CP PIN INV3 XLOC3 HG0 HGD ltac:(vm_compute; reflexivity) DS3 DC3 ltac:(lia)
                ltac:(unfold GzOpenS.GZERROR_TICKS, GzCloseM.GZCLOSE_TICKS_S in *; lia)) as [PREg PIN4].
    pose proof PREg as PREgx.
    destruct PREgx as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & MIg & _ & _ & _ & _ & (FSg & _ & FIg & _) & _) _].
     
    assert (MSGB : forall bm sm, gz_msg g = GzMsg bm sm ->
                     exists km, Lm bm = Some km /\ In km LBL
                                /\ LibBlkMapA.bmapA (DState.d_blocks d3) LBL3 bm = Some km
                                /\ In bm (gz_blks g) /\ In bm (GzStateBlkA.gz_ownedA g) /\ bm <> gz_self g).
    { intros bm sm EM. destruct (gzr_msgblkAU Lm g LBL bm sm HIH EM) as (IB & IO & (km & Lkm & Ikm)).
      exists km. split; [exact Lkm|]. split; [exact Ikm|]. split.
      - destruct FI3 as (FI3a & _ & _). apply (FI3a bm km); [| exact Lkm].
        intros Hin. destruct (FdB bm Hin) as (_ & _ & _ & NM). exact (NM bm sm EM eq_refl).
      - split; [exact IB|]. split; [exact IO|].
        intros E. destruct HIH as (HND & _ & _).
        assert (HT : In (gz_self g) (GzStateBlkA.gz_ownedA g)) by (rewrite <- E; exact IO).
        unfold GzStateBlkA.gz_ownedA, gz_blks in HT. unfold gz_blks in HND. simpl in HT, HND.
        exact (GzCloseKitP.nodup_cons_notin _ _ HND HT). }
     
    apply implMDA_prefixRAU.
    apply (gzr_m_gerrAU RNG3 _ ra3 (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t03 t13 t23 a03 a13 a23 a33 a43 a53 a63
             a73 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63 F3 fc3 m4 p (gz_err g) Hp ltac:(lia) HER C1204 MI3 FIg
             GB4 FP4).
    apply ExecF.evtF_done. cbv beta.
     
    unfold GzCloseKitP.gzr_k3.
    eapply (K_seq RNG3 (fun hk => GzErrorS.gz_msg_free_h hk g) (fun _ hk => GzCloseKitP.gzr_k4 g hk) d3)
      with (l2 := [ZHooksD.ZF (gz_self g); ZHooksD.ZF (gz_path_blk g)]).
    { exact (GzCloseKitP.run_msg _ _ _ _ _ [] g). }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT3.
      exact (GzCloseKitP.run_k4 _ _ _ _ _ l g r e' sy' SC). }
    eapply ImplAKit.implMDA_mono.
    { eapply HGERR with (LB := LB) (LBL := LBL3) (lo := lo) (B := B) (p := p) (g := g) (ma := ma).
      - rewrite unsigned_lit by lia. reflexivity.
      - exact Hp.
      - reflexivity.
      - reflexivity.
      - exact C1204.
      - exact HER.
      - exact C1284.
      - exact MSG4.
      - exists kS. split; [exact IkS3|]. split; [exact AkS | exact SkS].
      - exact GB4.
      - intros bm sm km EM Lkm. destruct (MSGB bm sm EM) as (km0 & Lkm0 & _ & Lkm3 & _ & IO & _).
        rewrite Lkm3 in Lkm. injection Lkm as <-.
        exact (AP bm km0 IO Lkm0).
      - unfold GzCloseCalleeSAU.ids_listedA, GzCloseCallee2SAU.msg_freesA. destruct (gz_msg_freed g) as [bf |] eqn:EF.
        + assert (EMb : exists sm, gz_msg g = GzMsg bf sm).
          { unfold gz_msg_freed in EF. destruct (gz_msg g) as [| bm sm]; [discriminate|].
            destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection EF as <-. exists sm. reflexivity. }
          destruct EMb as (sm & EM). destruct (MSGB bf sm EM) as (km0 & _ & _ & Lkm3 & _ & _ & _).
          split; [constructor; [intros Hn; inversion Hn | constructor]|].
          intros b [<- | []]. split; [exact (bmapA_lookupAU _ _ _ _ Lkm3)|].
          exists km0. split; [exact Lkm3 | exact (LibBlkMapA.bmapA_In _ _ _ _ Lkm3)].
        + split; [constructor|]. intros b [].
      - exact PREg. }
    intros [u4 d4] st4 RNG4 ms4 POST4.
    pose proof (@ATOP_hi rc) as AHI.
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (apply GzCloseKitAU.gzk_uskAU; lia).
    assert (RAd4 : 0 <= AddrAUS.f_gzclose_r + 0xdc < 2 ^ 64) by (vm_compute; split; [discriminate | reflexivity]).
    assert (RAf0 : 4096 <= AddrAUS.f_gzclose_r + 0xf8 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
    destruct POST4 as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d
                       & F4 & fc4 & m5 & LBL4 & E4 & CP4 & FD4 & (C120z & C128z)).
    subst ms4. cbn [snd].
    rewrite (ret_pc_even (AddrAUS.f_gzclose_r + 0xdc) ltac:(lia) ltac:(vm_compute; reflexivity)).
    pose proof FD4 as FD4x. destruct FD4x as (DE4 & LK4 & LS4 & BK4).
    assert (DT4 : DState.d_t d4 = DState.d_t d) by (rewrite DE4; exact DT3).
    assert (DA4 : DState.d_alloc_n d4 = DState.d_alloc_n d) by (rewrite DE4; exact DA3).
    assert (DS4 : DState.d_sched32 d4 = DState.d_sched32 d) by (rewrite DE4; exact DS3).
    assert (DC4 : DState.d_cfg d4 = DState.d_cfg d) by (rewrite DE4; exact DC3).
    set (Xg := GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d3) LBL3) p g) in *.
     
    assert (MSGF : forall b a, gz_msg_freed g = Some b -> GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d3) LBL3) [b] a ->
                     exists km sm, gz_msg g = GzMsg b sm /\ Lm b = Some km /\ In km LBL
                                   /\ LibBlkMapA.ab3_addr km <= a < LibBlkMapA.ab3_addr km + LibBlkMapA.ab3_size km
                                   /\ In b (gz_blks g) /\ In b (GzStateBlkA.gz_ownedA g) /\ b <> gz_self g).
    { intros b a EF (b' & k & [<- | []] & Lk & Hk).
      unfold gz_msg_freed in EF. destruct (gz_msg g) as [| bm sm] eqn:EM; [discriminate|].
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection EF as Eb. subst b.
      destruct (MSGB bm sm eq_refl) as (km & Lkm & Ikm & Lkm3 & IB & IO & NE).
      rewrite Lkm3 in Lk. injection Lk as <-.
      exists km, sm. exact (conj eq_refl (conj Lkm (conj Ikm (conj Hk (conj IB (conj IO NE)))))). }
    assert (XgH : forall a, Xg a -> exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros a [H | [H | (b & EF & HB)]].
      - exists kS. split; [exact IkS | lia].
      - exists kS. split; [exact IkS | lia].
      - destruct (MSGF b a EF HB) as (km & sm & _ & _ & Ikm & Hk & _). exists km. exact (conj Ikm Hk). }
    assert (XgF : forall a, Xg a -> GzStateBlkA.gzfpA Lm p g a).
    { intros a [H | [H | (b & EF & HB)]]; [left; lia | left; lia |].
      destruct (MSGF b a EF HB) as (km & sm & _ & Lkm & _ & Hk & IB & _ & NE).
      right. exists b, km. exact (conj IB (conj NE (conj Lkm Hk))). }
     
    destruct (gzr_stepAU L RNG m st d LB LBL FK ra sp tp fc lo B X3 st3 d3 m4 LBL3 fc3 RNG3 GZERRN_DEPTH_SAU Xg st4 d4 m5
                LBL4 fc4 RNG4 CP PIN INV3 XH3 DS3 DC3 DA3 HG0 HG8 HGD CP4 XgH) as [INV4 FRK4].
    assert (FR5 : rw_cells psegsAUS m5 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (apply FRK4; [lia | cbn [cells_size csize]; lia | exact FR4]).
     
    assert (MSF : forall b, In b (GzCloseCallee2SAU.msg_freesA g) -> exists bm sm, gz_msg g = GzMsg bm sm /\ b = bm).
    { unfold GzCloseCallee2SAU.msg_freesA. intros b Hb. destruct (gz_msg_freed g) as [bf |] eqn:EF; [| destruct Hb].
      destruct Hb as [<- | []]. unfold gz_msg_freed in EF. destruct (gz_msg g) as [| bm sm] eqn:EM; [discriminate|].
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection EF as Eb. subst bf. exists bm, sm. split; reflexivity. }
    assert (IkS4 : In kS LBL4).
    { apply (LS4 kS IkS3). intros b Hb Lb. destruct (MSF b Hb) as (bm & sm & EM & ->).
      destruct (MSGB bm sm EM) as (km & Lkm & _ & Lkm3 & IBm & _ & NE).
      rewrite Lkm3 in Lb. injection Lb as ->.
      destruct HIH as (_ & _ & HINJ). apply NE.
      exact (HINJ bm (gz_self g) kS kS IBm ltac:(unfold gz_blks; left; reflexivity) Lkm LkS eq_refl). }
    pose proof CP4 as CP4x. destruct CP4x as ((_ & MI5 & STK5 & _ & AH5 & _) & _).
    pose proof (gzr_blk_keepAU _ _ _ _ _ _ _ _ m4 m5 kS p AH3 AH5 (gzr_inLBLAU LB LBL3 FK kS IkS3)
                  (gzr_inLBLAU LB LBL4 FK kS IkS4) AkS SkS GB4) as GB5.
    assert (SCELL : forall (A : Z) (cs : list cell), p <= A -> A + Z.of_nat (cells_size cs) <= p + 120 ->
                      rw_cells psegsAUS m4 A cs -> rw_cells psegsAUS m5 A cs).
    { intros A cs HA1 HA2 RC.
      apply (K_cells_back GZERRN_DEPTH_SAU (Z_to_bv 64 (bv_unsigned sp - 32)) tp L RNG3 RNG4 LB LBL3 LBL4 FK Xg lo B m4 m5
               st4 d4 fc4 A cs CP4); [| exact RC].
      intros a Ha.
      destruct (K_heap_client L RNG3 _ (GzCallAU.gz_blocksA LB LBL3 FK) m4 kS
                  (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32))) a AH3 (gzr_inLBLAU LB LBL3 FK kS IkS3)
                  ltac:(rewrite AkS; lia)) as [CL NX].
      split; [lia|]. split; [exact CL|]. split; [| rewrite Y1; exact NX].
      intros [H | [H | (b & EF & HB)]]; [lia | lia |].
      destruct (MSGF b a EF HB) as (km & sm & _ & Lkm & _ & Hk & _ & IO & _).
      destruct (AP b km IO Lkm); lia. }
    pose proof (SCELL (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CFD4) as CFD5.
    pose proof (SCELL (p + 32) [C8 (Z_to_bv 64 pa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CPA4) as CPA5.
     
    assert (XH4 : forall a, X3 a \/ Xg a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a [H | H]; [exact (XH3 a H) | exact (XgH a H)]).
    assert (XLOC4 : forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ (X3 a \/ Xg a)).
    { intros a Ha HX. destruct (XH4 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzr_blk_offAU _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    destruct (K_next_pre GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S FREE_DEPTH_SAU 0 L RNG RNG4 m st d LB LBL FK ra
                (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xf8)) sp tp fc lo B (fun a => X3 a \/ Xg a) st4 d4 m5 LBL4 fc4
                CP PIN INV4 XLOC4 HF0 HFD' ltac:(rewrite unsigned_lit by lia; vm_compute; reflexivity) DS4 DC4
                ltac:(lia) ltac:(unfold GzCloseM.GZCLOSE_TICKS_S in *; lia)) as [PREp PIN5].
    pose proof PREp as PREpx.
    destruct PREpx as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & FIp & _) & _) _].
    pose proof (gzr_fpAU _ _ _ _ _ _ _ _ p AH5 IkS4 AkS SkS ltac:(lia)) as FP5.
     
    apply implMDA_prefixRAU.
    apply (gzr_m_pathAU RNG4 _ (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xdc)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0d t1d
             t2d (Z_to_bv 64 SHB) a0d a1d a2d a3d a4d a5d a6d a7d (Z_to_bv 64 (gz_err g)) s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3d t4d t5d t6d F4 fc4 m5 p pa Hp ltac:(lia) eq_refl CPA5 MI5 FIp GB5 FP5).
    intros a1'. apply ExecF.evtF_done. cbv beta.
     
    unfold GzCloseKitP.gzr_k4.
    eapply (K_seq RNG4 (fun hk => ZHooksS.gh_free hk (gz_path_blk g)) (fun _ hk => GzCloseKitP.gzr_k5 g hk) d4)
      with (l2 := [ZHooksD.ZF (gz_self g)]).
    { reflexivity. }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT4.
      exact (GzCloseKitP.run_k5 _ _ _ _ _ l g r e' sy' SC). }
     
    assert (PNM : forall bm sm, gz_msg g = GzMsg bm sm -> gz_path_blk g <> bm).
    { intros bm sm EM E. destruct HIH as (HND & _ & _). unfold gz_blks in HND. rewrite EM in HND. cbn [app] in HND.
      inversion HND as [| x l Hx Hl].
      apply (GzCloseKitP.nodup_cons_notin _ _ Hl).
      apply in_or_app; right. apply in_or_app; right. rewrite E. left. reflexivity. }
    assert (PNF : ~ In (gz_path_blk g) Fd) by (intros H; destruct (FdB _ H) as (_ & _ & NP & _); exact (NP eq_refl)).
    assert (PNMF : ~ In (gz_path_blk g) (GzCloseCallee2SAU.msg_freesA g)).
    { intros H. destruct (MSF _ H) as (bm & sm & EM & E). exact (PNM bm sm EM E). }
    assert (BKp3 : LibBlkMapA.bmapA (DState.d_blocks d3) LBL3 (gz_path_blk g) = Some kp).
    { destruct FI3 as (FI3a & _ & _). exact (FI3a _ kp PNF Lkp). }
    pose proof (BK4 _ kp PNMF BKp3) as BKp4.
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ BKp4) as Ikp4.
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Lkp) as Ikp.
    destruct (BLW kp (in_or_app _ _ _ (or_intror Ikp))) as (BP0 & BP1 & BP2).
    assert (LKp4 : ZHooksD.blk_lookup (gz_path_blk g) (DState.d_blocks d4) <> None).
    { rewrite LK4, (GzCloseKitP.existsb_notin _ _ PNMF).
      destruct FI3 as (_ & _ & FI3c). rewrite FI3c, (GzCloseKitP.existsb_notin _ _ PNF).
      exact (bmapA_lookupAU _ _ _ _ Lkp). }
    eapply ImplAKit.implMDA_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL4) (lo := lo) (B := B) (b := gz_path_blk g) (k := kp).
      - split; [constructor; [intros Hn; inversion Hn | constructor] |].
        intros b [<- | []]. split; [exact LKp4 | exists kp; exact (conj BKp4 Ikp4)].
      - exact BKp4.
      - rewrite unsigned_lit by lia. symmetry. exact Akp.
      - rewrite USK. rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. exact (proj1 (proj2 (proj2 (H_ROWS L Y13)))).
      - rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. intros HE. vm_compute in HE. discriminate HE.
      - exact PREp. }
    intros [u5 d5] st5 RNG5 ms5 POST5.
    destruct POST5 as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e
                       & F5 & fc5 & m6 & LBL5 & E5 & CP5 & FD5 & _).
    subst ms5. cbn [snd].
    rewrite (ret_pc_even (AddrAUS.f_gzclose_r + 0xf8) ltac:(lia) ltac:(vm_compute; reflexivity)).
    pose proof FD5 as FD5x. destruct FD5x as (DE5 & LK5 & LS5 & BK5).
    assert (DT5 : DState.d_t d5 = DState.d_t d) by (rewrite DE5; exact DT4).
    assert (DA5 : DState.d_alloc_n d5 = DState.d_alloc_n d) by (rewrite DE5; exact DA4).
    assert (DS5 : DState.d_sched32 d5 = DState.d_sched32 d) by (rewrite DE5; exact DS4).
    assert (DC5 : DState.d_cfg d5 = DState.d_cfg d) by (rewrite DE5; exact DC4).
    set (Xp := GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d4) LBL4) [gz_path_blk g]) in *.
     
    assert (PNS : gz_path_blk g <> gz_self g).
    { intros E. destruct HIH as (HND & _ & _). unfold gz_blks in HND. cbn [app] in HND.
      apply (GzCloseKitP.nodup_cons_notin _ _ HND). rewrite E. left. reflexivity. }
    assert (XpH : forall a, Xp a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros a (b' & k & [<- | []] & Lk & Hk). rewrite BKp4 in Lk. injection Lk as <-.
      exists kp. exact (conj Ikp Hk). }
    assert (XpF : forall a, Xp a -> GzStateBlkA.gzfpA Lm p g a).
    { intros a (b' & k & [<- | []] & Lk & Hk). rewrite BKp4 in Lk. injection Lk as <-.
      right. exists (gz_path_blk g), kp. split; [unfold gz_blks; right; left; reflexivity|].
      exact (conj PNS (conj Lkp Hk)). }
     
    destruct (gzr_stepAU L RNG m st d LB LBL FK ra sp tp fc lo B (fun a => X3 a \/ Xg a) st4 d4 m5 LBL4 fc4 RNG4
                FREE_DEPTH_SAU Xp st5 d5 m6 LBL5 fc5 RNG5 CP PIN INV4 XH4 DS4 DC4 DA4 HF0 HF8 HFD' CP5 XpH)
      as [INV5 FRK5].
    assert (FR6 : rw_cells psegsAUS m6 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (apply FRK5; [lia | cbn [cells_size csize]; lia | exact FR5]).
     
    assert (IkS5 : In kS LBL5).
    { apply (LS5 kS IkS4). intros b [<- | []] Lb. rewrite BKp4 in Lb. injection Lb as Ek.
      apply PNS. destruct HIH as (_ & _ & HINJ).
      exact (HINJ _ _ kp kS ltac:(unfold gz_blks; right; left; reflexivity) ltac:(unfold gz_blks; left; reflexivity)
               Lkp LkS (f_equal (fun k => fst (fst k)) Ek)). }
    pose proof CP5 as CP5x. destruct CP5x as ((_ & MI6 & STK6 & _ & AH6 & _) & _).
    pose proof (gzr_blk_keepAU _ _ _ _ _ _ _ _ m5 m6 kS p AH5 AH6 (gzr_inLBLAU LB LBL4 FK kS IkS4)
                  (gzr_inLBLAU LB LBL5 FK kS IkS5) AkS SkS GB5) as GB6.
    assert (CFD6 : rw_cells psegsAUS m6 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))]).
    { apply (K_cells_back FREE_DEPTH_SAU (Z_to_bv 64 (bv_unsigned sp - 32)) tp L RNG4 RNG5 LB LBL4 LBL5 FK Xp lo B m5 m6
               st5 d5 fc5 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] CP5); [| exact CFD5].
      intros a Ha. cbn [cells_size csize] in Ha.
      destruct (K_heap_client L RNG4 _ (GzCallAU.gz_blocksA LB LBL4 FK) m5 kS
                  (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32))) a AH5 (gzr_inLBLAU LB LBL4 FK kS IkS4)
                  ltac:(rewrite AkS; lia)) as [CL NX].
      split; [lia|]. split; [exact CL|]. split; [| rewrite Y1; exact NX].
      intros (b' & k & [<- | []] & Lk & Hk). rewrite BKp4 in Lk. injection Lk as <-.
      assert (IOp : In (gz_path_blk g) (GzStateBlkA.gz_ownedA g))
        by (unfold GzStateBlkA.gz_ownedA, gz_blks; simpl; left; reflexivity).
      destruct (AP (gz_path_blk g) kp IOp Lkp); lia. }
     
    assert (XH5 : forall a, (X3 a \/ Xg a) \/ Xp a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a [H | H]; [exact (XH4 a H) | exact (XpH a H)]).
    assert (XLOC5 : forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ ((X3 a \/ Xg a) \/ Xp a)).
    { intros a Ha HX. destruct (XH5 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzr_blk_offAU _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    destruct (K_resume GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S 0 L RNG RNG5 m st d LB LBL FK ra sp tp fc lo B
                (fun a => (X3 a \/ Xg a) \/ Xp a) st5 d5 m6 LBL5 fc5 CP PIN INV5 XLOC5 ltac:(lia) DS5 DC5
                ltac:(lia) ltac:(unfold GzCloseM.GZCLOSE_TICKS_S in *; lia)) as [CP6 PIN6].
    destruct (K_close_pre GZCLOSE_DEPTH_SAU 0 L RNG5 m6 st5 d5 LB LBL5 FK ra sp tp fc5 lo B CP6 HD_CLOSE)
      as (SYP & ERP & RI6 & RL6 & RE6).
    pose proof (gzr_fpAU _ _ _ _ _ _ _ _ p AH6 IkS5 AkS SkS ltac:(lia)) as FP6.
     
    assert (RUNC : ZHooksS.gh_close (ZHooksS.hooksS ZHooksD.G0) (gz_fd g) (ZHooksS.gs0 d5)
                   = Prog.MRet (r, ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])).
    { cbn [ZHooksS.hooksS ZHooksS.gh_close]. unfold ZHooksS.sys_step, ZHooksS.gs0.
      cbn [ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT5, SC. reflexivity. }
    unfold GzCloseKitP.gzr_k5.
    eapply (K_seq RNG5 (fun hk => ZHooksS.gh_close hk (gz_fd g)) (fun r0 hk => GzCloseKitP.gzr_k7 g r0 hk) d5)
      with (l2 := [ZHooksD.ZF (gz_self g)]).
    { exact RUNC. }
    { intros l. exact (GzCloseKitP.run_k7 _ _ _ _ _ l g r). }
    apply (K_lift_ghost RNG5 (fun hk => ZHooksS.gh_close hk (gz_fd g)) d5 r
             (ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])).
    { exact RUNC. }
    { reflexivity. }
    cbv beta. cbn [fst snd].
    set (d6 := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])
                 d5) in *.
    assert (ZE1 : DslZlibS.zt_sys (DState.d_t d6) = sy') by reflexivity.
    assert (ZE2 : DslZlibS.zt_errno (DState.d_t d6) = e') by reflexivity.
    assert (ZE3 : DState.d_alloc_n d6 = DState.d_alloc_n d5) by reflexivity.
    assert (ZE4 : DState.d_blocks d6 = DState.d_blocks d5) by reflexivity.
    assert (ZE5 : DState.d_sched32 d6 = DState.d_sched32 d5) by reflexivity.
    assert (ZE6 : DState.d_cfg d6 = DState.d_cfg d5) by reflexivity.
     
    apply (gzr_m_closeAU RNG5 _ (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xf8)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e
             t2e (Z_to_bv 64 SHB) a0e a1e a2e a3e a4e a5e a6e a7e s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3e t4e t5e t6e F5 fc5 m6 p (gz_fd g) (gz_err g) Hp ltac:(lia) eq_refl HFD HER CFD6 MI6 RI6 GB6 FP6).
    intros a1x.
     
    pose proof (HCLOSE RNG5 (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x124)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e
                  t2e (Z_to_bv 64 p) (Z_to_bv 64 SHB) (Z_to_bv 64 (gz_fd g)) a1x a2e a3e a4e a5e a6e a7e
                  (Z_to_bv 64 (gzr_maskAU (gz_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e F5 fc5 m6
                  (DslZlibS.zt_sys (DState.d_t d5)) (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d5))) (gz_fd g) lo
                  SYP ERP eq_refl HFD RI6 RL6 RE6) as HC.
    rewrite DT5 in HC.
    destruct (sys_close_eAU _ _ _ _ _ _ SC) as [SC2 EZ].
    rewrite SC2 in HC. cbv beta iota zeta in HC.
    eapply ExecF.evtF_mono; [exact HC|].
    intros ms7 (t0f & t1f & t2f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & m7
                & E7 & MU7 & WM7 & MI7 & ST7 & SC7 & EC7).
    subst ms7. cbv beta.
    assert (RA10c : 4096 <= AddrAUS.f_gzclose_r + 0x124 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
    assert (RA118 : 4096 <= AddrAUS.f_gzclose_r + 0x130 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
    rewrite (ret_pc_even (AddrAUS.f_gzclose_r + 0x124) ltac:(lia) ltac:(vm_compute; reflexivity)).
    rewrite EZ in EC7.
     
    pose proof (K_close_post GZCLOSE_DEPTH_SAU 0 L RNG5 m6 m7 st5 d5 d6 LB LBL5 FK ra sp tp fc5 lo B (fun _ => False) sy' e'
                  CP6 HD_CLOSE MU7 WM7 MI7 ST7 SC7 EC7 ZE1 ZE2 ZE3 ZE4 ZE5 ZE6) as POSTc.
    pose proof (K_trans GZCLOSE_DEPTH_SAU sp tp L RNG RNG5 RNG5 LB LBL LBL5 LBL5 FK
                  (fun a => (X3 a \/ Xg a) \/ Xp a) (fun _ => False) lo B m m6 m7 st5 st5 d5 d6 fc5 fc5 INV5 POSTc) as INV7.
    assert (FR7 : rw_cells psegsAUS m7 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (apply (K_close_frame GZCLOSE_DEPTH_SAU 0 L RNG5 m6 m7 st5 d5 LB LBL5 FK ra sp tp fc5 lo B
                   (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] CP6 HD_CLOSE MU7 WM7);
          [lia | cbn [cells_size csize]; lia | exact FR6]).
     
    assert (FV4 : GzCloseKitAU.gzk_freed_invAU Lm d d4 LBL LBL4 (Fd ++ GzCloseCallee2SAU.msg_freesA g)).
    { apply (GzCloseKitAU.gzk_freed_stepAU Lm d d3 d4 LBL LBL3 LBL4 Fd _ FI3 FD4).
      intros b Hb. destruct (MSF b Hb) as (bm & sm & EM & ->).
      destruct (MSGB bm sm EM) as (km & Lkm & _). split; [| exists km; exact Lkm].
      intros HF. destruct (FdB bm HF) as (_ & _ & _ & NM). exact (NM bm sm EM eq_refl). }
    assert (FV5 : GzCloseKitAU.gzk_freed_invAU Lm d d5 LBL LBL5
                    ((Fd ++ GzCloseCallee2SAU.msg_freesA g) ++ [gz_path_blk g])).
    { apply (GzCloseKitAU.gzk_freed_stepAU Lm d d4 d5 LBL LBL4 LBL5 _ _ FV4 FD5).
      intros b [<- | []]. split; [| exists kp; exact Lkp].
      intros HF. apply in_app_or in HF. destruct HF as [HF | HF]; [exact (PNF HF) | exact (PNMF HF)]. }
    pose proof (GzCloseKitAU.gzk_freed_sameAU Lm d d5 d6 LBL LBL5 _ FV5 ZE4) as FV6.
    assert (SNF : ~ In (gz_self g) ((Fd ++ GzCloseCallee2SAU.msg_freesA g) ++ [gz_path_blk g])).
    { intros HF. apply in_app_or in HF. destruct HF as [HF | HF].
      - apply in_app_or in HF. destruct HF as [HF | HF].
        + destruct (FdB _ HF) as (_ & NS & _). exact (NS eq_refl).
        + destruct (MSF _ HF) as (bm & sm & EM & E). destruct (MSGB bm sm EM) as (_ & _ & _ & _ & _ & _ & NE).
          exact (NE (eq_sym E)).
      - destruct HF as [E | []]. exact (PNS E). }
    assert (BKs6 : LibBlkMapA.bmapA (DState.d_blocks d6) LBL5 (gz_self g) = Some kS).
    { rewrite ZE4. destruct FV5 as (I1 & _ & _). exact (I1 _ kS SNF LkS). }
    assert (LKs6 : ZHooksD.blk_lookup (gz_self g) (DState.d_blocks d6) <> None).
    { rewrite ZE4. destruct FV5 as (_ & _ & I3). rewrite I3.
      rewrite (GzCloseKitP.existsb_notin _ _ SNF). exact (bmapA_lookupAU _ _ _ _ LkS). }
     
    assert (XH7 : forall a, ((X3 a \/ Xg a) \/ Xp a) \/ False ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a [H | []]; exact (XH5 a H)).
    assert (XLOC7 : forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ (((X3 a \/ Xg a) \/ Xp a) \/ False)).
    { intros a Ha HX. destruct (XH7 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzr_blk_offAU _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    destruct (K_next_pre GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S FREE_DEPTH_SAU 0 L RNG RNG5 m st d LB LBL FK ra
                (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x130)) sp tp fc lo B (fun a => ((X3 a \/ Xg a) \/ Xp a) \/ False)
                st5 d6 m7 LBL5 fc5 CP PIN INV7 XLOC7 HF0 HFD'
                ltac:(rewrite unsigned_lit by lia; vm_compute; reflexivity) (eq_trans ZE5 DS5) (eq_trans ZE6 DC5)
                ltac:(rewrite ZE3, DA5; lia) ltac:(rewrite ZE3, DA5; unfold GzCloseM.GZCLOSE_TICKS_S in *; lia))
      as [PREs PIN7].
     
    apply implMDA_prefixRAU.
    apply (gzr_m_selfAU RNG5 _ (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x124)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0f t1f
             t2f (Z_to_bv 64 SHB) (Z_to_bv 64 r) a1f a2f a3f a4f a5f a6f a7f (Z_to_bv 64 (gzr_maskAU (gz_err g))) s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3f t4f t5f t6f F5 fc5 m7 p RI6).
    apply ExecF.evtF_done. cbv beta.
    unfold GzCloseKitP.gzr_k7.
    eapply (K_seq RNG5 (fun hk => ZHooksS.gh_free hk (gz_self g)) (fun _ _ => ZIface.sret (GzCloseKitP.gzr_res g r)) d6)
      with (l2 := []).
    { reflexivity. }
    { intros l. reflexivity. }
    eapply ImplAKit.implMDA_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL5) (lo := lo) (B := B) (b := gz_self g) (k := kS).
      - split; [constructor; [intros Hn; inversion Hn | constructor] |].
        intros b [<- | []]. split; [exact LKs6 | exists kS; exact (conj BKs6 IkS5)].
      - exact BKs6.
      - rewrite unsigned_lit by lia. symmetry. exact AkS.
      - rewrite USK. rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. exact (proj2 (proj2 (proj2 (H_ROWS L Y13)))).
      - rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. intros HE. vm_compute in HE. discriminate HE.
      - exact PREs. }
    intros [u8 d8] st8 RNG8 ms8 POST8.
    destruct POST8 as (t0g & t1g & t2g & a0g & a1g & a2g & a3g & a4g & a5g & a6g & a7g & t3g & t4g & t5g & t6g
                       & F8 & fc8 & m8 & LBL8 & E8 & CP8 & FD8 & _).
    subst ms8. cbn [snd fst].
    rewrite (ret_pc_even (AddrAUS.f_gzclose_r + 0x130) ltac:(lia) ltac:(vm_compute; reflexivity)).
    set (Xs := GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d6) LBL5) [gz_self g]) in *.
    assert (XsH : forall a, Xs a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros a (b' & k & [<- | []] & Lk & Hk). rewrite BKs6 in Lk. injection Lk as <-. exists kS. exact (conj IkS Hk). }
    pose proof FD8 as FD8x. destruct FD8x as (DE8 & _ & _ & _).
    assert (DA8 : DState.d_alloc_n d8 = DState.d_alloc_n d) by (rewrite DE8; exact (eq_trans ZE3 DA5)).
    assert (DS8 : DState.d_sched32 d8 = DState.d_sched32 d) by (rewrite DE8; exact (eq_trans ZE5 DS5)).
    assert (DC8 : DState.d_cfg d8 = DState.d_cfg d) by (rewrite DE8; exact (eq_trans ZE6 DC5)).
    destruct (gzr_stepAU L RNG m st d LB LBL FK ra sp tp fc lo B (fun a => ((X3 a \/ Xg a) \/ Xp a) \/ False)
                st5 d6 m7 LBL5 fc5 RNG5 FREE_DEPTH_SAU Xs st8 d8 m8 LBL8 fc8 RNG8 CP PIN INV7 XH7
                (eq_trans ZE5 DS5) (eq_trans ZE6 DC5) (eq_trans ZE3 DA5) HF0 HF8 HFD' CP8 XsH)
      as [INV8 FRK8].
    assert (FR8 : rw_cells psegsAUS m8 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (apply FRK8; [lia | cbn [cells_size csize]; lia | exact FR7]).
    pose proof CP8 as CP8x. destruct CP8x as ((_ & _ & STK8 & _) & _). rewrite USK in STK8.
    assert (FV8 : GzCloseKitAU.gzk_freed_invAU Lm d d8 LBL LBL8
                    (((Fd ++ GzCloseCallee2SAU.msg_freesA g) ++ [gz_path_blk g]) ++ [gz_self g])).
    { apply (GzCloseKitAU.gzk_freed_stepAU Lm d d6 d8 LBL LBL5 LBL8 _ _ FV6 FD8).
      intros b [<- | []]. split; [exact SNF | exists kS; exact LkS]. }
     
    assert (XH8 : forall a, (((X3 a \/ Xg a) \/ Xp a) \/ False) \/ Xs a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a [H | H]; [exact (XH7 a H) | exact (XsH a H)]).
    assert (XLOC8 : forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ ((((X3 a \/ Xg a) \/ Xp a) \/ False) \/ Xs a)).
    { intros a Ha HX. destruct (XH8 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzr_blk_offAU _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    destruct (K_resume GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S 0 L RNG RNG8 m st d LB LBL FK ra sp tp fc lo B
                (fun a => (((X3 a \/ Xg a) \/ Xp a) \/ False) \/ Xs a) st8 d8 m8 LBL8 fc8 CP PIN INV8 XLOC8 ltac:(lia)
                DS8 DC8 ltac:(lia) ltac:(unfold GzCloseM.GZCLOSE_TICKS_S in *; lia)) as [CP9 _].
    pose proof CP9 as CP9x.
    destruct CP9x as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (FS9 & _ & IM9 & _) & _) _].
    assert (RS9 : ExecF.rng RNG8 lo (bv_unsigned sp - lo))
      by (apply (ExecF.rng_sub RNG8 lo (ABase.al_top L - lo)); [exact FS9 | lia | lia]).
     
    apply (@ZliftSKitA.zliftS_idleA aptrA (ModelA.amallocD RESV) ModelA.afreeD RNG8 Z ZHooksD.G0
             (fun _ => ZIface.sret (GzCloseKitP.gzr_res g r)) (GzCloseKitP.gzr_res g r) d8 st8).
    { reflexivity. }
    pose proof (GzCloseKitP.sys_close_r _ _ _ _ _ _ SC) as R01.
    replace (Z_to_bv 64 (bv_unsigned sp - 32)) with (Z_to_bv 64 (bv_unsigned sp + -32)) by (f_equal; lia).
    apply (@gzr_m_retAU rc RNG8 _ ra sp gp tp s0 s1 s2 (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x130)) t0g t1g t2g (Z_to_bv 64 p)
             a0g a1g a2g a3g a4g a5g a6g a7g s3 s4 s5 s6 s7 s8 s9 s10 s11 t3g t4g t5g t6g F8 fc8 m8 lo r (gz_err g)
             R01 HER FR8 STK8 ltac:(lia) ltac:(lia) ltac:(lia) RS9 IM9).
    intros a0r a1r EA0 _.
    apply ExecF.evtF_done.
     
    hnf.
    exists t0g, t1g, t2g, a1r, a2g, a3g, a4g, a5g, a6g, a7g, t3g, t4g, t5g, t6g, F8, fc8, m8, LBL8.
    split; [subst a0r; reflexivity|].
    split.
    - apply (K_weaken GZCLOSE_DEPTH_SAU sp tp L RNG LB LBL FK _ _ lo m st8 d8 m8 LBL8 fc8 B RNG8 INV8).
      intros a [[[[H | H] | H] | []] | H].
      + left. exact (XF3 a H).
      + left. exact (XgF a H).
      + left. exact (XpF a H).
      + right. destruct H as (b' & k & [<- | []] & Lk & Hk). rewrite BKs6 in Lk. injection Lk as <-.
        exists (gz_self g), kS. split; [left; reflexivity|]. exact (conj LkS Hk).
    - intros k Hk. destruct FV8 as (_ & I2 & _).
      destruct (I2 k Hk) as [H | (b & Hb & Hbk)]; [left; exact H | right].
      exists b. split; [| exact Hbk].
      apply in_app_or in Hb. destruct Hb as [Hb | [<- | []]]; [| unfold gz_blks; left; reflexivity].
      apply in_app_or in Hb. destruct Hb as [Hb | [<- | []]]; [| unfold gz_blks; right; left; reflexivity].
      apply in_app_or in Hb. destruct Hb as [Hb | Hb]; [exact (proj1 (FdB b Hb)) |].
      destruct (MSF b Hb) as (bm & sm & EM & ->). destruct (MSGB bm sm EM) as (_ & _ & _ & _ & IB & _). exact IB.
  Qed.

   
   
   
   
  Lemma gzr_shadow_lowAU : forall x, 0 <= x < 2 ^ 47 -> 0 <= shadow_of x /\ shadow_of x < HIGHMEM_LO.
  Proof.
    intros x Hx. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma gzr_frame_keepAU : forall (m m1 : mem) (sp A : Z) (cs : list cell),
    munch [(sp - 32, sp)] m m1 -> wmono psegsAUS m m1 ->
    0 <= A -> A + Z.of_nat (cells_size cs) <= sp - 32 -> sp <= 2 ^ 64 ->
    rw_cells psegsAUS m A cs -> rw_cells psegsAUS m1 A cs.
  Proof.
    intros m m1 sp A cs MU WM HA0 HA1 HSP RC.
    apply (GzLeafKeepAU.rw_cells_agree_wkA m m1 A cs RC); [intros a _; exact (WM (Mem.wa a)) |].
    intros a Ha. apply MU. rewrite Mem.wa_unsigned by lia. cbn [Frame.outside fst snd]. split; [lia | exact I].
  Qed.

   
  Lemma gzr_frame_blkAU : forall (m m1 : mem) (sp lo p : Z),
    munch [(sp - 32, sp)] m m1 -> ATOP <= lo -> lo + 32 <= sp ->
    gz_blkA m p -> gz_blkA m1 p.
  Proof.
    intros m m1 sp lo p MU LOA LO (AL & SZ & RV).
    pose proof (@ATOP_lo rc) as ALO.
    split; [exact AL|]. split; [| exact RV].
    assert (P0 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    apply (GzLeafStateAU.shz0_agreeA psegsAUS m m1 p 248 ltac:(lia) ltac:(lia) SZ).
    intros x Hx. destruct (gzr_shadow_lowAU x ltac:(lia)) as [S0 S1].
    apply MU. rewrite Mem.wa_unsigned by (unfold HIGHMEM_LO in S1; lia).
    cbn [Frame.outside fst snd]. split; [unfold HIGHMEM_LO in S1; lia | exact I].
  Qed.

   
  Lemma gzr_msg_moveAU : forall (m m' : mem) (Lx Lx' : N -> option ablk3) (g : gzst) (ma : Z),
    GzLeafStateAU.msg_okA m Lx g ma ->
    (forall bm sm km, gz_msg g = GzMsg bm sm -> Lx bm = Some km ->
       Lx' bm = Some km
       /\ (forall x, LibBlkMapA.ab3_addr km <= x < LibBlkMapA.ab3_addr km + LibBlkMapA.ab3_size km ->
             m' (Mem.wa x) = m (Mem.wa x) /\ m' (Mem.wa (shadow_of x)) = m (Mem.wa (shadow_of x))
             /\ (wview psegsAUS m (Mem.wa x) <> None -> wview psegsAUS m' (Mem.wa x) <> None))) ->
    GzLeafStateAU.msg_okA m' Lx' g ma.
  Proof.
    intros m m' Lx Lx' g ma H K. unfold GzLeafStateAU.msg_okA in *.
    destruct (gz_msg g) as [| bm sm] eqn:EM; [exact H|].
    destruct H as (NE & (km & Lkm & Akm & Skm) & RC & SH).
    destruct (K bm sm km eq_refl Lkm) as (L'km & KX).
    pose proof (rw_cells_bound psegsAUS _ _ _ RC) as [B0 B1].
    split; [exact NE|]. split; [exists km; exact (conj L'km (conj Akm Skm))|].
    split.
    - apply (GzLeafKeepAU.rw_cells_agree_wkA m m' ma _ RC).
      + intros x Hx. cbn [cells_size csize] in Hx. exact (proj2 (proj2 (KX x ltac:(lia)))).
      + intros x Hx. cbn [cells_size csize] in Hx. exact (proj1 (KX x ltac:(lia))).
    - apply (GzLeafStateAU.blk_shA_agree m m' ma _ B0 SH).
      + exact (proj1 (proj2 (KX ma ltac:(lia)))).
      + intros x Hx. exact (proj1 (proj2 (KX x ltac:(lia)))).
  Qed.

   
  Lemma gzr_cells_stepAU : forall (Dk : Z) (spk tp : word) (L : alayout) (RNG RNG' : footprint)
      (LB LBL LBL' : list ablk3) (FK : list ablock) (Xk : Z -> Prop) (lo B : Z) (m m' : mem) (s : astateA)
      (st' : PStateA) (d' : DSA) (fc' : bv 32) (kS : ablk3) (p A : Z) (cs : list cell),
    call_postA Dk spk tp L RNG LB LBL FK Xk lo m st' d' m' LBL' fc' B RNG' -> tp = Z_to_bv 64 RATPA ->
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> In kS LBL -> LibBlkMapA.ab3_addr kS = p ->
    248 <= LibBlkMapA.ab3_size kS ->
    (forall a, Xk a -> ~ (p <= a < p + 136)) ->
    p <= A -> A + Z.of_nat (cells_size cs) <= p + 136 ->
    rw_cells psegsAUS m A cs -> rw_cells psegsAUS m' A cs.
  Proof.
    intros Dk spk tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' s st' d' fc' kS p A cs Hpost TP HA IkS AkS SkS NX HA1 HA2
      RC.
    apply (K_cells_back Dk spk tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' st' d' fc' A cs Hpost); [| exact RC].
    intros a Ha.
    destruct (K_heap_client L RNG s (GzCallAU.gz_blocksA LB LBL FK) m kS (bv_unsigned spk) a HA
                (gzr_inLBLAU LB LBL FK kS IkS) ltac:(rewrite AkS; lia)) as [CL NXS].
    destruct (gzr_belowAU _ _ _ _ _ _ _ kS HA IkS) as (B0 & B1 & B2).
    pose proof (@ATOP_hi rc) as AHI.
    split; [lia|]. split; [exact CL|]. split; [| rewrite TP; exact NXS].
    intros HX. exact (NX a HX ltac:(lia)).
  Qed.

   
  Lemma gzr_msg_calleeAU : forall (Dk : Z) (spk tp : word) (L : alayout) (RNG RNG' : footprint)
      (LB LBL LBL' : list ablk3) (FK : list ablock) (Xk : Z -> Prop) (lo B : Z) (m m' : mem) (s : astateA)
      (st' : PStateA) (d' : DSA) (fc' : bv 32) (Lx Lx' : N -> option ablk3) (g : gzst) (ma : Z),
    call_postA Dk spk tp L RNG LB LBL FK Xk lo m st' d' m' LBL' fc' B RNG' -> tp = Z_to_bv 64 RATPA ->
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m ->
    (forall bm sm km, gz_msg g = GzMsg bm sm -> Lx bm = Some km ->
       Lx' bm = Some km /\ In km LBL /\ In km LBL'
       /\ forall a, LibBlkMapA.ab3_addr km <= a < LibBlkMapA.ab3_addr km + LibBlkMapA.ab3_size km -> ~ Xk a) ->
    GzLeafStateAU.msg_okA m Lx g ma -> GzLeafStateAU.msg_okA m' Lx' g ma.
  Proof.
    intros Dk spk tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' s st' d' fc' Lx Lx' g ma Hpost TP HA K MSG.
    pose proof Hpost as Hq. destruct Hq as ((_ & _ & _ & _ & AH2 & _ & AP2 & _) & _).
    apply (gzr_msg_moveAU m m' Lx Lx' g ma MSG).
    intros bm sm km EM Lkm. destruct (K bm sm km EM Lkm) as (L'km & Ikm & Ikm' & NX).
    split; [exact L'km|]. intros x Hx.
    destruct (gzr_belowAU _ _ _ _ _ _ _ km HA Ikm) as (B0 & B1 & B2).
    pose proof (@ATOP_hi rc) as AHI.
    destruct (K_heap_client L RNG s _ m km (bv_unsigned spk) x HA (gzr_inLBLAU LB LBL FK km Ikm) Hx) as [CL NXS].
    assert (NOT : ~ (Xk x \/ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp x))
      by (intros [H | H]; [exact (NX x Hx H) | rewrite TP in H; exact (NXS H)]).
    destruct (C_APRES _ _ _ m m' x AP2 ltac:(lia) CL NOT) as [E W].
    split; [exact E|]. split; [| exact W].
    exact (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG s _ m L RNG' _ _ m' (fst (fst km)) (LibBlkMapA.ab3_addr km)
             (LibBlkMapA.ab3_size km) x HA AH2 (gzr_inLBLAU LB LBL FK km Ikm) (gzr_inLBLAU LB LBL' FK km Ikm') Hx).
  Qed.

   
   
   
  Theorem gzclose_r_walkAU :
    @GzCloseFullSAU.gzclose_r_spec_sAU_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep gz_rhinv
      GZCLOSE_DEPTH_SAU LOCPS.
  Proof.
    unfold GzCloseFullSAU.gzclose_r_spec_sAU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc L RNG m st d LB LBL FK p g lo B Ha0 Hp HMD PIN PRE.
    unfold GzCloseFullSAU.gzclose_preA, GzCloseFullSAU.cpreA in PRE.
    destruct PRE as (CP & (HREP & HRHI & _) & HIH).
    specialize (HRHI HMD).
    destruct (gzrepA_fieldsAU _ _ _ _ _ _ HREP)
      as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & C120 & C128 & RS & BS & RG & AP & BF & GB).
    set (Lm := GzCloseFullSAU.gzc_LA d LBL) in *.
    destruct BS as (kS & LkS & AkS & SkS).
    destruct RS as ((kp & Lkp & Akp & _) & _ & _ & MSG & BUFS & STRM).
    destruct RG as (_ & _ & _ & RFD & RSZ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RER & _).
    unfold gz_s32, gz_u32 in RFD, RSZ, RER.
    assert (IkS : In kS LBL).
    { destruct HIH as (_ & HIN & _). destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Lk & Ik).
      rewrite LkS in Lk. injection Lk as <-. exact Ik. }
    pose proof CP as CPx.
    destruct CPx as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                     (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
    destruct (gzr_sys_preAU _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof HD_CLOSE as HDC.
    destruct (gzr_belowAU _ _ _ _ _ _ _ kS P1 IkS) as (BS0 & BS1 & BS2).
    pose proof (gzr_fpAU _ _ _ _ _ _ _ _ p P1 IkS AkS SkS ltac:(lia)) as FP0.
    pose proof P15 as P15x. destruct P15x as (FS0 & _ & FI0 & _).
    assert (FST : rng RNG lo (bv_unsigned sp - lo))
      by (apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo)); [exact FS0 | lia | lia]).
    assert (PB : p + 248 <= 2 ^ 64) by (clear - BS2 AkS SkS AHI; lia).
    assert (LO32 : lo + 32 <= bv_unsigned sp) by (clear - LD HDC; lia).
    assert (LOA : ATOP <= lo) by (clear - P9; lia).
    assert (SEP0 : p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p) by (left; clear - BS2 AkS SkS P9 LD HDC; lia).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0. clear Ha0.
    rewrite HMD in CMD.
    unfold GzCloseFullSAU.gzclose_r_zA.
     
    apply implMDA_prefixRAU.
    apply (@gzr_m_entryAU rc RNG _ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 F fc m lo p (gz_size g) eq_refl Hp PB RSZ CMD CSZ P10 ST0 LO32 LOA FST FI0 (L6 m P11) GB FP0 SEP0).
    intros m1 a0x a1x a2x MU1 WM1 MI1 ST1 FR1.
     
    assert (STm1 : stk psegsAUS m1 lo (bv_unsigned sp)).
    { replace (bv_unsigned sp) with (bv_unsigned sp + -32 + Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra]))
        by (cbn [cells_size csize]; lia).
      apply stk_release; [replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) by lia; exact ST1 | exact FR1 | lia]. }
    assert (WFX : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp - 32) (bv_unsigned sp)
                    (fun _ => False) [(bv_unsigned sp - 32, bv_unsigned sp)])
      by (apply Forall_cons; [left; cbn [fst snd]; lia | apply Forall_nil]).
    pose proof (K_frame_post GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S L RNG m m1 st d LB LBL FK ra sp tp fc lo B
                  (fun _ => False) [(bv_unsigned sp - 32, bv_unsigned sp)] CP ltac:(lia) MU1 WM1 WFX MI1 STm1) as POST0.
     
    assert (SB : p + 248 <= bv_unsigned sp - 32) by lia.
    assert (KEEP1 : forall (A : Z) (cs : list cell), p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 ->
                      rw_cells psegsAUS m A cs -> rw_cells psegsAUS m1 A cs)
      by (intros A cs HA1 HA2 RC; exact (gzr_frame_keepAU m m1 (bv_unsigned sp) A cs MU1 WM1 ltac:(lia) ltac:(lia)
                                           ltac:(lia) RC)).
    pose proof (KEEP1 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CFD) as CFD1.
    pose proof (KEEP1 (p + 32) [C8 (Z_to_bv 64 pa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CPA) as CPA1.
    pose proof (KEEP1 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C120)
      as C1201.
    pose proof (KEEP1 (p + 128) [C8 (Z_to_bv 64 ma)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C128) as C1281.
    pose proof (gzr_frame_blkAU m m1 (bv_unsigned sp) lo p MU1 ltac:(lia) ltac:(lia) GB) as GB1.
    assert (MSG1 : GzLeafStateAU.msg_okA m1 Lm g ma).
    { apply (gzr_msg_moveAU m m1 Lm Lm g ma MSG). intros bm sm km EM Lkm. split; [exact Lkm|].
      destruct (gzr_msgblkAU Lm g LBL bm sm HIH EM) as (_ & _ & (km' & Lkm' & Ikm')).
      rewrite Lkm in Lkm'. injection Lkm' as <-.
      destruct (gzr_belowAU _ _ _ _ _ _ _ km P1 Ikm') as (BM0 & BM1 & BM2).
      intros x Hx. destruct (gzr_shadow_lowAU x ltac:(lia)) as [S0 S1]. unfold HIGHMEM_LO in S1.
      split; [| split; [| exact (WM1 (Mem.wa x))]].
      - apply MU1. rewrite Mem.wa_unsigned by lia. cbn [Frame.outside fst snd]. split; [lia | exact I].
      - apply MU1. rewrite Mem.wa_unsigned by lia. cbn [Frame.outside fst snd]. split; [lia | exact I]. }
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (apply GzCloseKitAU.gzk_uskAU; lia).
    pose proof HD_FREE as (HF0 & HF8 & HFD').
    split.
    { intros NZ.
      destruct (RHINV_BUFSA m Lm p g HRHI NZ) as ((bi & si & EIN) & (bo & so & EOUT) & (z & s & EST & ISC)).
      assert (BUF1 : GzStateP.gz_bufs g = true).
      { destruct (GzStateP.gz_bufs g) eqn:EB; [reflexivity|]. destruct (BF eq_refl) as [E _]. rewrite EIN in E.
        discriminate E. }
      destruct (BUFS BUF1) as [BI BO]. rewrite EIN in BI. rewrite EOUT in BO.
      destruct BI as ((kbi & Lkbi & Akbi & _) & _). destruct BO as ((kbo & Lkbo & Akbo & _) & _).
      unfold GzLeafStateAU.gz_strm_okA in STRM. rewrite EST in STRM.
      pose proof (KEEP1 (p + 56) [C8 (Z_to_bv 64 oa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) COA) as COA1.
      pose proof (KEEP1 (p + 48) [C8 (Z_to_bv 64 ia)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CIA) as CIA1.
       
      assert (GBE : gz_blks g = [gz_self g; gz_path_blk g; bi; bo] ++ (GzCloseKitP.msg_blks g ++ gz_inf_blks s)).
      { unfold gz_blks, GzCloseKitP.msg_blks. rewrite EIN, EOUT, EST. reflexivity. }
      pose proof HIH as (HND & HIN & HINJ).
      rewrite GBE in HND.
      assert (INB : forall b, In b ([gz_self g; gz_path_blk g; bi; bo] ++ (GzCloseKitP.msg_blks g ++ gz_inf_blks s)) ->
                    In b (gz_blks g)) by (intros b Hb; rewrite GBE; exact Hb).
      assert (Ibi : In bi (gz_blks g)) by (apply INB; right; right; left; reflexivity).
      assert (Ibo : In bo (gz_blks g)) by (apply INB; right; right; right; left; reflexivity).
      assert (Iinf : forall b, In b (gz_inf_blks s) -> In b (gz_blks g))
        by (intros b Hb; apply INB; apply in_or_app; right; apply in_or_app; right; exact Hb).
      assert (Imsg : forall b, In b (GzCloseKitP.msg_blks g) -> In b (gz_blks g))
        by (intros b Hb; apply INB; apply in_or_app; right; apply in_or_app; left; exact Hb).
      assert (IKB : forall b k, In b (gz_blks g) -> Lm b = Some k -> In k LBL).
      { intros b k Hb Lk. destruct (HIN b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-. exact Ik'. }
      assert (ND4 : forall x y, In x [gz_self g; gz_path_blk g; bi; bo] ->
                      In y (GzCloseKitP.msg_blks g ++ gz_inf_blks s) -> x <> y)
        by (intros x y Hx Hy; exact (nodup_app_neqAU _ _ x y HND Hx Hy)).
      assert (NDmi : forall x y, In x (GzCloseKitP.msg_blks g) -> In y (gz_inf_blks s) -> x <> y)
        by (intros x y Hx Hy; exact (nodup_app_neqAU _ _ x y (nodup_app_rAU _ _ HND) Hx Hy)).
      assert (NSo : gz_self g <> bo)
        by exact (nodup_app_neqAU [gz_self g; gz_path_blk g; bi] ([bo] ++ (GzCloseKitP.msg_blks g ++ gz_inf_blks s))
                    (gz_self g) bo HND (or_introl eq_refl) (or_introl eq_refl)).
      assert (NSi : gz_self g <> bi)
        by exact (nodup_app_neqAU [gz_self g; gz_path_blk g] ([bi; bo] ++ (GzCloseKitP.msg_blks g ++ gz_inf_blks s))
                    (gz_self g) bi HND (or_introl eq_refl) (or_introl eq_refl)).
      assert (NPo : gz_path_blk g <> bo)
        by exact (nodup_app_neqAU [gz_self g; gz_path_blk g; bi] ([bo] ++ (GzCloseKitP.msg_blks g ++ gz_inf_blks s))
                    (gz_path_blk g) bo HND (or_intror (or_introl eq_refl)) (or_introl eq_refl)).
      assert (NPi : gz_path_blk g <> bi)
        by exact (nodup_app_neqAU [gz_self g; gz_path_blk g] ([bi; bo] ++ (GzCloseKitP.msg_blks g ++ gz_inf_blks s))
                    (gz_path_blk g) bi HND (or_intror (or_introl eq_refl)) (or_introl eq_refl)).
      assert (Nio : bi <> bo)
        by exact (nodup_app_neqAU [gz_self g; gz_path_blk g; bi] ([bo] ++ (GzCloseKitP.msg_blks g ++ gz_inf_blks s))
                    bi bo HND (or_intror (or_intror (or_introl eq_refl))) (or_introl eq_refl)).
      assert (MSGBK : forall bm sm, gz_msg g = GzMsg bm sm -> In bm (GzCloseKitP.msg_blks g))
        by (intros bm sm EM; unfold GzCloseKitP.msg_blks; rewrite EM; left; reflexivity).
      pose proof (IKB bi kbi Ibi Lkbi) as Ikbi. pose proof (IKB bo kbo Ibo Lkbo) as Ikbo.
      destruct (gzr_belowAU _ _ _ _ _ _ _ kbi P1 Ikbi) as (KI0 & KI1 & KI2).
      destruct (gzr_belowAU _ _ _ _ _ _ _ kbo P1 Ikbo) as (KO0 & KO1 & KO2).
       
      assert (DISJ : forall b1 b2 k1 k2 a, In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 ->
                       Lm b1 = Some k1 -> Lm b2 = Some k2 ->
                       LibBlkMapA.ab3_addr k1 <= a < LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 ->
                       ~ (LibBlkMapA.ab3_addr k2 <= a < LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2)).
      { intros b1 b2 k1 k2 a H1 H2 NE Lk1 Lk2 A1 A2. apply NE.
        pose proof (A_BLKEQ L RNG _ _ m k1 k2 a P1 (gzr_inLBLAU LB LBL FK k1 (IKB b1 k1 H1 Lk1))
                      (gzr_inLBLAU LB LBL FK k2 (IKB b2 k2 H2 Lk2)) A1 A2) as E.
        subst k2. exact (HINJ b1 b2 k1 k1 H1 H2 Lk1 Lk2 eq_refl). }
      assert (IOw : forall b, In b (GzCloseKitP.msg_blks g ++ gz_inf_blks s) \/ b = bi \/ b = bo ->
                    In b (GzStateBlkA.gz_ownedA g)).
      { intros b Hb. unfold GzStateBlkA.gz_ownedA. rewrite GBE. simpl.
        destruct Hb as [Hb | [-> | ->]]; [right; right; right; exact Hb | right; left; reflexivity |
                                            right; right; left; reflexivity]. }
       
      apply ExecF.evtF_done. cbv beta.
      replace (Z_to_bv 64 (bv_unsigned sp + -32)) with (Z_to_bv 64 (bv_unsigned sp - 32)) by (f_equal; lia).
      destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g))
        as [[r e'] sy'] eqn:SC.
      apply (K_run_eq RNG (fun hk => GzCloseM.gzclose_r_m hk g) (fun hk => GzCloseKitP.gzr_prog g z s bo bi hk) d st).
      { exact (GzCloseKitP.run_prog_eq _ _ _ _ _ _ g r e' sy' SC z s bi si bo so NZ EST ISC EIN EOUT). }
      unfold GzCloseKitP.gzr_prog.
      eapply (K_seq RNG (fun hk => GzCloseM.gzc_strm_end hk (GzInf z s)) (fun _ hk => GzCloseKitP.gzr_k1 g bo bi hk) d)
        with (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g)
                    :: GzCloseKitP.msglog g ++ [ZHooksD.ZF bi; ZHooksD.ZF bo]).
      { exact (GzCloseKitP.run_end _ _ _ _ _ [] z s ISC). }
      { intros l. exact (GzCloseKitP.run_k1 _ _ _ _ _ l g r e' sy' SC bo bi). }
       
      assert (INF1 : gz_infrep m1 Lm (p + 136) z s).
      { apply (FIK m m1 Lm Lm (p + 136) z s STRM (fun b _ => eq_refl) (GzLeafKeepAU.gz_wkeepA_of_wmono _ m m1 WM1)).
        - intros a Ha.
          assert (AR : 0 <= a < ATOP).
          { destruct Ha as [Ha | (b & k & Hb & Lk & Hk)].
            - unfold GzStateP.gz_zs_kept in Ha. clear - Ha BS0 BS2 AkS SkS. lia.
            - destruct (gzr_belowAU _ _ _ _ _ _ _ k P1 (IKB b k (Iinf b Hb) Lk)) as (K0 & K1 & K2).
              clear - Hk K0 K2. lia. }
          destruct (gzr_shadow_lowAU a ltac:(lia)) as [S0 S1]. unfold HIGHMEM_LO in S1.
          split; apply MU1; rewrite Mem.wa_unsigned by lia; cbn [Frame.outside fst snd]; split; (lia || exact I).
        - intros a Ha.
          assert (AR : 0 <= a < ATOP) by (clear - Ha BS0 BS2 AkS SkS; lia).
          destruct (gzr_shadow_lowAU a ltac:(lia)) as [S0 S1]. unfold HIGHMEM_LO in S1.
          apply MU1; rewrite Mem.wa_unsigned by lia; cbn [Frame.outside fst snd]; split; (lia || exact I).
        - intros b k Hb Lk.
          destruct (gzr_belowAU _ _ _ _ _ _ _ k P1 (IKB b k (Iinf b Hb) Lk)) as (K0 & K1 & K2).
          destruct (gzr_shadow_lowAU (LibBlkMapA.ab3_addr k) ltac:(lia)) as [S0 S1]. unfold HIGHMEM_LO in S1.
          apply MU1. rewrite Mem.wa_unsigned by lia. cbn [Frame.outside fst snd]. split; [lia | exact I]. }
      assert (IDSI : GzCloseCalleeSAU.ids_listedA d LBL (gz_inf_blks s)).
      { split; [exact (nodup_app_rAU _ _ (nodup_app_rAU _ _ HND)) |].
        intros b Hb. destruct (HIN b (Iinf b Hb)) as (k & Lk & Ik).
        split; [exact (bmapA_lookupAU _ _ _ _ Lk) | exists k; exact (conj Lk Ik)]. }
      assert (NSI : forall b, In b (gz_inf_blks s) -> LibBlkMapA.bmapA (DState.d_blocks d) LBL b <> Some kS).
      { intros b Hb Lb. apply (ND4 (gz_self g) b (or_introl eq_refl) (in_or_app _ _ _ (or_intror Hb))).
        symmetry. exact (HINJ b (gz_self g) kS kS (Iinf b Hb) ltac:(unfold gz_blks; left; reflexivity) Lb LkS eq_refl). }
      pose proof HD_IEND as (HI0 & HI8 & HID).
      pose proof (K_first_pre GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S IEND_DEPTH_SAU 0 L RNG m m1 st d LB LBL FK ra
                    (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x7c)) sp tp fc lo B [(bv_unsigned sp - 32, bv_unsigned sp)]
                    CP HI0 HID ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia)
                    ltac:(rewrite unsigned_lit by lia; vm_compute; reflexivity) MU1 WM1 WFX MI1 STm1) as PREi.
      pose proof PREi as PREix. destruct PREix as [(AH1 & _) _].
      eapply ImplAKit.implMDA_mono.
      { eapply HIEND with (LB := LB) (LBL := LBL) (lo := lo) (B := B) (pv := p + 136) (z := z) (s := s).
        - rewrite unsigned_lit by lia. reflexivity.
        - exact INF1.
        - exact ISC.
        - exact IDSI.
        - exists kS. split; [exact IkS|]. split; [lia|]. split; [lia | exact NSI].
        - exact PREi. }
      intros [ui d1] st1 RNG1 ms1 POST1.
      destruct POST1 as (t0i & t1i & t2i & a0i & a1i & a2i & a3i & a4i & a5i & a6i & a7i & t3i & t4i & t5i & t6i
                         & F1 & fc1 & m2 & LBL1 & E1 & CP1 & FD1 & _).
      subst ms1. cbn [snd].
      assert (RA74 : 4096 <= AddrAUS.f_gzclose_r + 0x7c < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
      rewrite (ret_pc_even (AddrAUS.f_gzclose_r + 0x7c) ltac:(lia) ltac:(vm_compute; reflexivity)).
      pose proof FD1 as FD1x. destruct FD1x as (DE1 & LK1 & LS1 & BK1).
      assert (DT1 : DState.d_t d1 = DState.d_t d) by (rewrite DE1; reflexivity).
      assert (DA1 : DState.d_alloc_n d1 = DState.d_alloc_n d) by (rewrite DE1; reflexivity).
      assert (DS1 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite DE1; reflexivity).
      assert (DC1 : DState.d_cfg d1 = DState.d_cfg d) by (rewrite DE1; reflexivity).
      set (Xi := fun a => GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) (gz_inf_blks s) a
                          \/ (p + 136 + 56 <= a < p + 136 + 64)) in *.
      assert (XiH : forall a, Xi a ->
                exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
      { intros a [(b & k & Hb & Lk & Hk) | Ha].
        - exists k. split; [exact (IKB b k (Iinf b Hb) Lk) | exact Hk].
        - exists kS. split; [exact IkS | lia]. }
      assert (XiF : forall a, Xi a -> GzStateBlkA.gzfpA Lm p g a).
      { intros a [(b & k & Hb & Lk & Hk) | Ha]; [| left; lia].
        right. exists b, k. split; [exact (Iinf b Hb)|]. split; [| exact (conj Lk Hk)].
        intros E. apply (ND4 (gz_self g) b (or_introl eq_refl) (in_or_app _ _ _ (or_intror Hb))). symmetry; exact E. }
      assert (XiS : forall a, Xi a -> ~ (p <= a < p + 136)).
      { intros a [(b & k & Hb & Lk & Hk) | Ha] Hpa; [| lia].
        destruct (AP b k (IOw b (or_introl (in_or_app _ _ _ (or_intror Hb)))) Lk); lia. }
      destruct (gzr_stepAU L RNG m st d LB LBL FK ra sp tp fc lo B (fun _ => False) st d m1 LBL fc RNG
                  IEND_DEPTH_SAU Xi st1 d1 m2 LBL1 fc1 RNG1 CP PIN POST0 (fun a H => False_ind _ H) eq_refl eq_refl
                  eq_refl HI0 HI8 HID CP1 XiH) as [INV1 FRK1].
      assert (FR2 : rw_cells psegsAUS m2 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
        by (apply FRK1; [lia | cbn [cells_size csize]; lia | exact FR1]).
      pose proof (LS1 kS IkS NSI) as IkS1.
      pose proof CP1 as CP1x. destruct CP1x as ((_ & MI2 & _ & _ & AH2 & _) & _).
      assert (SC1 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 136 ->
                      rw_cells psegsAUS m1 A cs -> rw_cells psegsAUS m2 A cs)
        by (intros A cs HA1 HA2 RC; exact (gzr_cells_stepAU _ _ _ _ _ _ _ _ _ _ _ _ _ m1 m2 _ _ _ _ kS p A cs CP1 Y1
                                              AH1 IkS AkS SkS XiS HA1 HA2 RC)).
      pose proof (SC1 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CFD1) as CFD2.
      pose proof (SC1 (p + 32) [C8 (Z_to_bv 64 pa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CPA1) as CPA2.
      pose proof (SC1 (p + 48) [C8 (Z_to_bv 64 ia)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CIA1) as CIA2.
      pose proof (SC1 (p + 56) [C8 (Z_to_bv 64 oa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) COA1) as COA2.
      pose proof (SC1 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C1201)
        as C1202.
      pose proof (SC1 (p + 128) [C8 (Z_to_bv 64 ma)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C1281) as C1282.
      pose proof (gzr_blk_keepAU _ _ _ _ _ _ _ _ m1 m2 kS p AH1 AH2 (gzr_inLBLAU LB LBL FK kS IkS)
                    (gzr_inLBLAU LB LBL1 FK kS IkS1) AkS SkS GB1) as GB2.
      pose proof (gzr_fpAU _ _ _ _ _ _ _ _ p AH2 IkS1 AkS SkS ltac:(lia)) as FP2.
      assert (MSG2 : GzLeafStateAU.msg_okA m2 (LibBlkMapA.bmapA (DState.d_blocks d1) LBL1) g ma).
      { apply (gzr_msg_calleeAU _ _ _ _ _ _ _ _ _ _ _ _ _ m1 m2 _ _ _ _ Lm _ g ma CP1 Y1 AH1); [| exact MSG1].
        intros bm sm km EM Lkm.
        pose proof (MSGBK bm sm EM) as Ibm.
        assert (NI : ~ In bm (gz_inf_blks s)) by (intros H; exact (NDmi bm bm Ibm H eq_refl)).
        pose proof (IKB bm km (Imsg bm Ibm) Lkm) as Ikm.
        split; [exact (BK1 bm km NI Lkm)|]. split; [exact Ikm|]. split.
        - apply (LS1 km Ikm). intros b Hb Lb. apply NI.
          rewrite (HINJ b bm km km (Iinf b Hb) (Imsg bm Ibm) Lb Lkm eq_refl) in Hb. exact Hb.
        - intros a Ha [(b & k & Hb & Lk & Hk) | Ha2].
          + exact (DISJ bm b km k a (Imsg bm Ibm) (Iinf b Hb) (NDmi bm b Ibm Hb) Lkm Lk Ha Hk).
          + destruct (AP bm km (IOw bm (or_introl (in_or_app _ _ _ (or_introl Ibm)))) Lkm); lia. }
       
      assert (XLOC1 : forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ (False \/ Xi a)).
      { intros a Ha [[] | HX]. destruct (XiH a HX) as (k & Hk & Hka).
        rewrite Y1 in Ha. exact (proj1 (gzr_blk_offAU _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
      destruct (K_next_pre GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S FREE_DEPTH_SAU 0 L RNG RNG1 m st d LB LBL FK ra
                  (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x98)) sp tp fc lo B (fun a => False \/ Xi a) st1 d1 m2 LBL1 fc1
                  CP PIN INV1 XLOC1 HF0 HFD' ltac:(rewrite unsigned_lit by lia; vm_compute; reflexivity) DS1 DC1
                  ltac:(rewrite DA1; lia) ltac:(rewrite DA1; unfold GzCloseM.GZCLOSE_TICKS_S in *; lia))
        as [PREo PIN2].
      pose proof PREo as PREox.
      destruct PREox as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & IMo & _) & _) _].
       
      apply implMDA_prefixRAU.
      apply (gzr_m_outAU RNG1 _ (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x7c)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0i t1i
               t2i (Z_to_bv 64 SHB) a0i a1i a2i a3i a4i a5i a6i a7i s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3i t4i t5i t6i F1 fc1
               m2 p oa Hp PB eq_refl COA2 MI2 IMo GB2 FP2).
      intros a1o. apply ExecF.evtF_done. cbv beta.
      unfold GzCloseKitP.gzr_k1.
      eapply (K_seq RNG1 (fun hk => ZHooksS.gh_free hk bo) (fun _ hk => GzCloseKitP.gzr_k2 g bi hk) d1)
        with (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: GzCloseKitP.msglog g ++ [ZHooksD.ZF bi]).
      { reflexivity. }
      { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT1.
        exact (GzCloseKitP.run_k2 _ _ _ _ _ l g r e' sy' SC bi). }
      assert (NIo : ~ In bo (gz_inf_blks s))
        by (intros H; exact (ND4 bo bo (or_intror (or_intror (or_intror (or_introl eq_refl))))
                               (in_or_app _ _ _ (or_intror H)) eq_refl)).
      pose proof (BK1 bo kbo NIo Lkbo) as BKo1.
      assert (LKo1 : ZHooksD.blk_lookup bo (DState.d_blocks d1) <> None).
      { rewrite LK1, (GzCloseKitP.existsb_notin _ _ NIo). exact (bmapA_lookupAU _ _ _ _ Lkbo). }
      eapply ImplAKit.implMDA_mono.
      { eapply HFREE with (LB := LB) (LBL := LBL1) (lo := lo) (B := B) (b := bo) (k := kbo).
        - split; [constructor; [intros Hn; inversion Hn | constructor] |].
          intros b [<- | []]. split; [exact LKo1 | exists kbo; exact (conj BKo1 (LibBlkMapA.bmapA_In _ _ _ _ BKo1))].
        - exact BKo1.
        - rewrite unsigned_lit by lia. symmetry. exact Akbo.
        - rewrite USK. rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. exact (proj1 (H_ROWS L Y13)).
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. intros HE. vm_compute in HE. discriminate HE.
        - exact PREo. }
      intros [uo d2] st2 RNG2 ms2 POST2.
      destruct POST2 as (t0o & t1o & t2o & a0o & a1o' & a2o & a3o & a4o & a5o & a6o & a7o & t3o & t4o & t5o & t6o
                         & F2 & fc2 & m3 & LBL2 & E2 & CP2 & FD2 & _).
      subst ms2. cbn [snd].
      assert (RA90 : 4096 <= AddrAUS.f_gzclose_r + 0x98 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
      rewrite (ret_pc_even (AddrAUS.f_gzclose_r + 0x98) ltac:(lia) ltac:(vm_compute; reflexivity)).
      pose proof FD2 as FD2x. destruct FD2x as (DE2 & LK2 & LS2 & BK2).
      assert (DT2 : DState.d_t d2 = DState.d_t d) by (rewrite DE2; exact DT1).
      assert (DA2 : DState.d_alloc_n d2 = DState.d_alloc_n d) by (rewrite DE2; exact DA1).
      assert (DS2 : DState.d_sched32 d2 = DState.d_sched32 d) by (rewrite DE2; exact DS1).
      assert (DC2 : DState.d_cfg d2 = DState.d_cfg d) by (rewrite DE2; exact DC1).
      set (Xo := GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d1) LBL1) [bo]) in *.
      assert (XoK : forall a, Xo a -> LibBlkMapA.ab3_addr kbo <= a < LibBlkMapA.ab3_addr kbo + LibBlkMapA.ab3_size kbo)
        by (intros a (b' & k & [<- | []] & Lk & Hk); rewrite BKo1 in Lk; injection Lk as <-; exact Hk).
      assert (XoH : forall a, Xo a ->
                exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
        by (intros a H; exists kbo; exact (conj Ikbo (XoK a H))).
      assert (XoF : forall a, Xo a -> GzStateBlkA.gzfpA Lm p g a)
        by (intros a H; right; exists bo, kbo; exact (conj Ibo (conj (fun E => NSo (eq_sym E)) (conj Lkbo (XoK a H))))).
      assert (XoS : forall a, Xo a -> ~ (p <= a < p + 136)).
      { intros a H Hpa. pose proof (XoK a H). destruct (AP bo kbo (IOw bo (or_intror (or_intror eq_refl))) Lkbo); lia. }
      assert (XH1 : forall a, False \/ Xi a ->
                exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
        by (intros a [[] | H]; exact (XiH a H)).
      destruct (gzr_stepAU L RNG m st d LB LBL FK ra sp tp fc lo B (fun a => False \/ Xi a) st1 d1 m2 LBL1 fc1 RNG1
                  FREE_DEPTH_SAU Xo st2 d2 m3 LBL2 fc2 RNG2 CP PIN INV1 XH1 DS1 DC1 DA1 HF0 HF8 HFD' CP2 XoH)
        as [INV2 FRK2].
      assert (FR3 : rw_cells psegsAUS m3 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
        by (apply FRK2; [lia | cbn [cells_size csize]; lia | exact FR2]).
      assert (IkS2 : In kS LBL2).
      { apply (LS2 kS IkS1). intros b [<- | []] Lb. rewrite BKo1 in Lb. injection Lb as Ek. apply NSo.
        symmetry. exact (HINJ bo (gz_self g) kbo kS Ibo ltac:(unfold gz_blks; left; reflexivity) Lkbo LkS
                           (f_equal (fun k => fst (fst k)) Ek)). }
      pose proof CP2 as CP2x. destruct CP2x as ((_ & MI3 & _ & _ & AH3 & _) & _).
      assert (SC2 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 136 ->
                      rw_cells psegsAUS m2 A cs -> rw_cells psegsAUS m3 A cs)
        by (intros A cs HA1 HA2 RC; exact (gzr_cells_stepAU _ _ _ _ _ _ _ _ _ _ _ _ _ m2 m3 _ _ _ _ kS p A cs CP2 Y1
                                              AH2 IkS1 AkS SkS XoS HA1 HA2 RC)).
      pose proof (SC2 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CFD2) as CFD3.
      pose proof (SC2 (p + 32) [C8 (Z_to_bv 64 pa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CPA2) as CPA3.
      pose proof (SC2 (p + 48) [C8 (Z_to_bv 64 ia)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CIA2) as CIA3.
      pose proof (SC2 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C1202)
        as C1203.
      pose proof (SC2 (p + 128) [C8 (Z_to_bv 64 ma)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C1282) as C1283.
      pose proof (gzr_blk_keepAU _ _ _ _ _ _ _ _ m2 m3 kS p AH2 AH3 (gzr_inLBLAU LB LBL1 FK kS IkS1)
                    (gzr_inLBLAU LB LBL2 FK kS IkS2) AkS SkS GB2) as GB3.
      pose proof (gzr_fpAU _ _ _ _ _ _ _ _ p AH3 IkS2 AkS SkS ltac:(lia)) as FP3.
      assert (MSG3 : GzLeafStateAU.msg_okA m3 (LibBlkMapA.bmapA (DState.d_blocks d2) LBL2) g ma).
      { apply (gzr_msg_calleeAU _ _ _ _ _ _ _ _ _ _ _ _ _ m2 m3 _ _ _ _ (LibBlkMapA.bmapA (DState.d_blocks d1) LBL1) _ g ma
                 CP2 Y1 AH2); [| exact MSG2].
        intros bm sm km EM Lkm.
        pose proof (MSGBK bm sm EM) as Ibm.
        assert (NI : ~ In bm (gz_inf_blks s)) by (intros H; exact (NDmi bm bm Ibm H eq_refl)).
        assert (Lkm0 : Lm bm = Some km).
        { destruct (HIN bm (Imsg bm Ibm)) as (k0 & Lk0 & _). rewrite (BK1 bm k0 NI Lk0) in Lkm. congruence. }
        assert (NEo : bm <> bo)
          by (intros E; exact (ND4 bo bm (or_intror (or_intror (or_intror (or_introl eq_refl))))
                                 (in_or_app _ _ _ (or_introl Ibm)) (eq_sym E))).
        pose proof (IKB bm km (Imsg bm Ibm) Lkm0) as Ikm.
        assert (Ikm1 : In km LBL1).
        { apply (LS1 km Ikm). intros b Hb Lb. apply NI.
          rewrite (HINJ b bm km km (Iinf b Hb) (Imsg bm Ibm) Lb Lkm0 eq_refl) in Hb. exact Hb. }
        split; [exact (BK2 bm km (fun H => NEo (match H with or_introl E => eq_sym E | or_intror F => False_ind _ F end))
                         Lkm)|].
        split; [exact Ikm1|]. split.
        - apply (LS2 km Ikm1). intros b [<- | []] Lb. rewrite BKo1 in Lb. injection Lb as Ek. apply NEo.
          symmetry. exact (HINJ bo bm kbo km Ibo (Imsg bm Ibm) Lkbo Lkm0 (f_equal (fun k => fst (fst k)) Ek)).
        - intros a Ha H. exact (DISJ bm bo km kbo a (Imsg bm Ibm) Ibo NEo Lkm0 Lkbo Ha (XoK a H)). }
       
      assert (XH2 : forall a, (False \/ Xi a) \/ Xo a ->
                exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
        by (intros a [H | H]; [exact (XH1 a H) | exact (XoH a H)]).
      assert (XLOC2 : forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ ((False \/ Xi a) \/ Xo a)).
      { intros a Ha HX. destruct (XH2 a HX) as (k & Hk & Hka).
        rewrite Y1 in Ha. exact (proj1 (gzr_blk_offAU _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
      destruct (K_next_pre GZCLOSE_DEPTH_SAU GzCloseM.GZCLOSE_TICKS_S FREE_DEPTH_SAU 0 L RNG RNG2 m st d LB LBL FK ra
                  (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xb4)) sp tp fc lo B (fun a => (False \/ Xi a) \/ Xo a) st2 d2 m3
                  LBL2 fc2 CP PIN INV2 XLOC2 HF0 HFD' ltac:(rewrite unsigned_lit by lia; vm_compute; reflexivity) DS2 DC2
                  ltac:(rewrite DA2; lia) ltac:(rewrite DA2; unfold GzCloseM.GZCLOSE_TICKS_S in *; lia))
        as [PREn PIN3].
      pose proof PREn as PREnx.
      destruct PREnx as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & IMn & _) & _) _].
       
      apply implMDA_prefixRAU.
      apply (gzr_m_inAU RNG2 _ (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0x98)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0o t1o
               t2o (Z_to_bv 64 SHB) a0o a1o' a2o a3o a4o a5o a6o a7o s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3o t4o t5o t6o F2 fc2
               m3 p ia Hp PB eq_refl CIA3 MI3 IMn GB3 FP3).
      intros a1n. apply ExecF.evtF_done. cbv beta.
      unfold GzCloseKitP.gzr_k2.
      eapply (K_seq RNG2 (fun hk => ZHooksS.gh_free hk bi) (fun _ hk => GzCloseKitP.gzr_k3 g hk) d2)
        with (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: GzCloseKitP.msglog g).
      { reflexivity. }
      { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT2.
        exact (GzCloseKitP.run_k3 _ _ _ _ _ l g r e' sy' SC). }
      assert (NIi : ~ In bi (gz_inf_blks s))
        by (intros H; exact (ND4 bi bi (or_intror (or_intror (or_introl eq_refl)))
                               (in_or_app _ _ _ (or_intror H)) eq_refl)).
      assert (NIio : ~ In bi [bo]) by (intros [E | []]; exact (Nio (eq_sym E))).
      pose proof (BK2 bi kbi NIio (BK1 bi kbi NIi Lkbi)) as BKi2.
      assert (LKi2 : ZHooksD.blk_lookup bi (DState.d_blocks d2) <> None).
      { rewrite LK2, (GzCloseKitP.existsb_notin _ _ NIio), LK1, (GzCloseKitP.existsb_notin _ _ NIi).
        exact (bmapA_lookupAU _ _ _ _ Lkbi). }
      eapply ImplAKit.implMDA_mono.
      { eapply HFREE with (LB := LB) (LBL := LBL2) (lo := lo) (B := B) (b := bi) (k := kbi).
        - split; [constructor; [intros Hn; inversion Hn | constructor] |].
          intros b [<- | []]. split; [exact LKi2 | exists kbi; exact (conj BKi2 (LibBlkMapA.bmapA_In _ _ _ _ BKi2))].
        - exact BKi2.
        - rewrite unsigned_lit by lia. symmetry. exact Akbi.
        - rewrite USK. rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. exact (proj1 (proj2 (H_ROWS L Y13))).
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. intros HE. vm_compute in HE. discriminate HE.
        - exact PREn. }
      intros [un d3] st3 RNG3 ms3 POST3.
      destruct POST3 as (t0n & t1n & t2n & a0n & a1n' & a2n & a3n & a4n & a5n & a6n & a7n & t3n & t4n & t5n & t6n
                         & F3 & fc3 & m4 & LBL3 & E3 & CP3 & FD3 & _).
      subst ms3. cbn [snd].
      assert (RAac : 4096 <= AddrAUS.f_gzclose_r + 0xb4 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
      rewrite (ret_pc_even (AddrAUS.f_gzclose_r + 0xb4) ltac:(lia) ltac:(vm_compute; reflexivity)).
      pose proof FD3 as FD3x. destruct FD3x as (DE3 & LK3 & LS3 & BK3).
      assert (DT3 : DState.d_t d3 = DState.d_t d) by (rewrite DE3; exact DT2).
      assert (DA3 : DState.d_alloc_n d3 = DState.d_alloc_n d) by (rewrite DE3; exact DA2).
      assert (DS3 : DState.d_sched32 d3 = DState.d_sched32 d) by (rewrite DE3; exact DS2).
      assert (DC3 : DState.d_cfg d3 = DState.d_cfg d) by (rewrite DE3; exact DC2).
      set (Xn := GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d2) LBL2) [bi]) in *.
      assert (XnK : forall a, Xn a -> LibBlkMapA.ab3_addr kbi <= a < LibBlkMapA.ab3_addr kbi + LibBlkMapA.ab3_size kbi)
        by (intros a (b' & k & [<- | []] & Lk & Hk); rewrite BKi2 in Lk; injection Lk as <-; exact Hk).
      assert (XnH : forall a, Xn a ->
                exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
        by (intros a H; exists kbi; exact (conj Ikbi (XnK a H))).
      assert (XnS : forall a, Xn a -> ~ (p <= a < p + 136)).
      { intros a H Hpa. pose proof (XnK a H). destruct (AP bi kbi (IOw bi (or_intror (or_introl eq_refl))) Lkbi); lia. }
      destruct (gzr_stepAU L RNG m st d LB LBL FK ra sp tp fc lo B (fun a => (False \/ Xi a) \/ Xo a) st2 d2 m3 LBL2 fc2
                  RNG2 FREE_DEPTH_SAU Xn st3 d3 m4 LBL3 fc3 RNG3 CP PIN INV2 XH2 DS2 DC2 DA2 HF0 HF8 HFD' CP3 XnH)
        as [INV3 FRK3].
      assert (FR4 : rw_cells psegsAUS m4 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
        by (apply FRK3; [lia | cbn [cells_size csize]; lia | exact FR3]).
      pose proof CP3 as CP3x. destruct CP3x as ((_ & _ & _ & _ & AH4 & _) & _).
      assert (IkS3 : In kS LBL3).
      { apply (LS3 kS IkS2). intros b [<- | []] Lb. rewrite BKi2 in Lb. injection Lb as Ek. apply NSi.
        symmetry. exact (HINJ bi (gz_self g) kbi kS Ibi ltac:(unfold gz_blks; left; reflexivity) Lkbi LkS
                           (f_equal (fun k => fst (fst k)) Ek)). }
      assert (SC3 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 136 ->
                      rw_cells psegsAUS m3 A cs -> rw_cells psegsAUS m4 A cs)
        by (intros A cs HA1 HA2 RC; exact (gzr_cells_stepAU _ _ _ _ _ _ _ _ _ _ _ _ _ m3 m4 _ _ _ _ kS p A cs CP3 Y1
                                              AH3 IkS2 AkS SkS XnS HA1 HA2 RC)).
      pose proof (SC3 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CFD3) as CFD4.
      pose proof (SC3 (p + 32) [C8 (Z_to_bv 64 pa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CPA3) as CPA4.
      pose proof (SC3 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C1203)
        as C1204.
      pose proof (SC3 (p + 128) [C8 (Z_to_bv 64 ma)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C1283) as C1284.
      pose proof (gzr_blk_keepAU _ _ _ _ _ _ _ _ m3 m4 kS p AH3 AH4 (gzr_inLBLAU LB LBL2 FK kS IkS2)
                    (gzr_inLBLAU LB LBL3 FK kS IkS3) AkS SkS GB3) as GB4.
      assert (MSG4 : GzLeafStateAU.msg_okA m4 (LibBlkMapA.bmapA (DState.d_blocks d3) LBL3) g ma).
      { apply (gzr_msg_calleeAU _ _ _ _ _ _ _ _ _ _ _ _ _ m3 m4 _ _ _ _ (LibBlkMapA.bmapA (DState.d_blocks d2) LBL2) _ g ma
                 CP3 Y1 AH3); [| exact MSG3].
        intros bm sm km EM Lkm.
        pose proof (MSGBK bm sm EM) as Ibm.
        assert (NI : ~ In bm (gz_inf_blks s)) by (intros H; exact (NDmi bm bm Ibm H eq_refl)).
        assert (NEo : bm <> bo)
          by (intros E; exact (ND4 bo bm (or_intror (or_intror (or_intror (or_introl eq_refl))))
                                 (in_or_app _ _ _ (or_introl Ibm)) (eq_sym E))).
        assert (NEi : bm <> bi)
          by (intros E; exact (ND4 bi bm (or_intror (or_intror (or_introl eq_refl)))
                                 (in_or_app _ _ _ (or_introl Ibm)) (eq_sym E))).
        assert (Lkm0 : Lm bm = Some km).
        { destruct (HIN bm (Imsg bm Ibm)) as (k0 & Lk0 & _).
          rewrite (BK2 bm k0 (fun H => NEo (match H with or_introl E => eq_sym E | or_intror F => False_ind _ F end))
                     (BK1 bm k0 NI Lk0)) in Lkm.
          congruence. }
        pose proof (IKB bm km (Imsg bm Ibm) Lkm0) as Ikm.
        assert (Ikm2 : In km LBL2).
        { apply (LS2 km (LS1 km Ikm ltac:(intros b Hb Lb; apply NI;
                                         rewrite (HINJ b bm km km (Iinf b Hb) (Imsg bm Ibm) Lb Lkm0 eq_refl) in Hb;
                                         exact Hb))).
          intros b [<- | []] Lb. rewrite BKo1 in Lb. injection Lb as Ek. apply NEo.
          symmetry. exact (HINJ bo bm kbo km Ibo (Imsg bm Ibm) Lkbo Lkm0 (f_equal (fun k => fst (fst k)) Ek)). }
        split; [exact (BK3 bm km (fun H => NEi (match H with or_introl E => eq_sym E | or_intror F => False_ind _ F end))
                         Lkm)|].
        split; [exact Ikm2|]. split.
        - apply (LS3 km Ikm2). intros b [<- | []] Lb. rewrite BKi2 in Lb. injection Lb as Ek. apply NEi.
          symmetry. exact (HINJ bi bm kbi km Ibi (Imsg bm Ibm) Lkbi Lkm0 (f_equal (fun k => fst (fst k)) Ek)).
        - intros a Ha H. exact (DISJ bm bi km kbi a (Imsg bm Ibm) Ibi NEi Lkm0 Lkbi Ha (XnK a H)). }
       
      assert (FV1 : GzCloseKitAU.gzk_freed_invAU Lm d d1 LBL LBL1 ([] ++ gz_inf_blks s)).
      { apply (GzCloseKitAU.gzk_freed_stepAU Lm d d d1 LBL LBL LBL1 [] _ (GzCloseKitAU.gzk_freed_inv0AU d LBL) FD1).
        intros b Hb. split; [intros [] |]. destruct (HIN b (Iinf b Hb)) as (k & Lk & _). exists k; exact Lk. }
      assert (FV2 : GzCloseKitAU.gzk_freed_invAU Lm d d2 LBL LBL2 (([] ++ gz_inf_blks s) ++ [bo])).
      { apply (GzCloseKitAU.gzk_freed_stepAU Lm d d1 d2 LBL LBL1 LBL2 _ _ FV1 FD2).
        intros b [<- | []]. split; [exact NIo | exists kbo; exact Lkbo]. }
      assert (FV3 : GzCloseKitAU.gzk_freed_invAU Lm d d3 LBL LBL3 ((([] ++ gz_inf_blks s) ++ [bo]) ++ [bi])).
      { apply (GzCloseKitAU.gzk_freed_stepAU Lm d d2 d3 LBL LBL2 LBL3 _ _ FV2 FD3).
        intros b [<- | []]. split; [| exists kbi; exact Lkbi].
        intros H. apply in_app_or in H. destruct H as [H | H]; [exact (NIi H) | exact (NIio H)]. }
      assert (FdB : forall b, In b ((([] ++ gz_inf_blks s) ++ [bo]) ++ [bi]) ->
                      In b (gz_blks g) /\ b <> gz_self g /\ b <> gz_path_blk g
                      /\ (forall bm sm, gz_msg g = GzMsg bm sm -> b <> bm)).
      { intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb | [<- | []]].
        - apply in_app_or in Hb. destruct Hb as [Hb | [<- | []]].
          + cbn [app] in Hb. split; [exact (Iinf b Hb)|].
            split; [intros E; exact (ND4 (gz_self g) b (or_introl eq_refl) (in_or_app _ _ _ (or_intror Hb)) (eq_sym E))|].
            split; [intros E; exact (ND4 (gz_path_blk g) b (or_intror (or_introl eq_refl))
                                       (in_or_app _ _ _ (or_intror Hb)) (eq_sym E))|].
            intros bm sm EM E. exact (NDmi bm b (MSGBK bm sm EM) Hb (eq_sym E)).
          + split; [exact Ibo|]. split; [intros E; exact (NSo (eq_sym E))|]. split; [intros E; exact (NPo (eq_sym E))|].
            intros bm sm EM E. exact (ND4 bo bm (or_intror (or_intror (or_intror (or_introl eq_refl))))
                                        (in_or_app _ _ _ (or_introl (MSGBK bm sm EM))) E).
        - split; [exact Ibi|]. split; [intros E; exact (NSi (eq_sym E))|]. split; [intros E; exact (NPi (eq_sym E))|].
          intros bm sm EM E. exact (ND4 bi bm (or_intror (or_intror (or_introl eq_refl)))
                                      (in_or_app _ _ _ (or_introl (MSGBK bm sm EM))) E). }
       
      assert (XF3 : forall a, ((False \/ Xi a) \/ Xo a) \/ Xn a -> GzStateBlkA.gzfpA Lm p g a).
      { intros a [[[[] | H] | H] | H]; [exact (XiF a H) | exact (XoF a H) |].
        right. exists bi, kbi. exact (conj Ibi (conj (fun E => NSi (eq_sym E)) (conj Lkbi (XnK a H)))). }
      assert (XH3 : forall a, ((False \/ Xi a) \/ Xo a) \/ Xn a ->
                exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
        by (intros a [H | H]; [exact (XH2 a H) | exact (XnH a H)]).
       
      exact (gzr_tailAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc L RNG m st d LB LBL FK p g lo B
               (Z_to_bv 64 (AddrAUS.f_gzclose_r + 0xb4)) t0n t1n t2n a0n a1n' a2n a3n a4n a5n a6n a7n t3n t4n t5n t6n
               F3 fc3 m4 st3 d3 LBL3 (fun a => ((False \/ Xi a) \/ Xo a) \/ Xn a) RNG3
               kS kp pa ma r e' sy' ((([] ++ gz_inf_blks s) ++ [bo]) ++ [bi])
               Hp RER RFD CP PIN HIH AP LkS AkS SkS IkS Lkp Akp SC INV3 XF3 XH3 FV3 FdB DT3 DA3 DS3 DC3 FR4 CFD4 CPA4
               C1204 C1284 MSG4 GB4). }
     
    intros Z0. apply ExecF.evtF_done. cbv beta.
    replace (Z_to_bv 64 (bv_unsigned sp + -32)) with (Z_to_bv 64 (bv_unsigned sp - 32)) by (f_equal; lia).
    destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g))
      as [[r e'] sy'] eqn:SC.
    apply (K_run_eq RNG (fun hk => GzCloseM.gzclose_r_m hk g) (fun hk => GzCloseKitP.gzr_k3 g hk) d st).
    { exact (GzCloseKitP.run_prog0 _ _ _ _ _ _ g r e' sy' SC Z0). }
    exact (gzr_tailAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc L RNG m st d LB LBL FK p g lo B
             ra t0 t1 t2 a0x a1x a2x a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m1 st d LBL (fun _ => False) RNG
             kS kp pa ma r e' sy' []
             Hp RER RFD CP PIN HIH AP LkS AkS SkS IkS Lkp Akp SC POST0
             (fun a H => False_ind _ H) (fun a H => False_ind _ H) (GzCloseKitAU.gzk_freed_inv0AU d LBL)
             (fun b H => False_ind _ H) eq_refl eq_refl eq_refl eq_refl FR1 CFD1 CPA1 C1201 C1281 MSG1 GB1).
  Qed.
End GzCloseRWalkAU.
