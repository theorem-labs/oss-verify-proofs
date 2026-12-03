(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hclearA A_flag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Definition A_DPD : Z := AddrA.f_deflatePending.    



Definition apdA_geo (sp lo pv S pc bc : Z) : Prop :=
  lo + 16 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 16
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ AddrA.img_hi <= S /\ AddrA.img_hi <= pv /\ AddrA.img_hi <= lo
  /\ AddrA.img_hi <= pc /\ pc mod 4 = 0 /\ amem_rng pc 4 /\ (pc + 4 <= sp - 16 \/ sp <= pc)
  /\ (pc + 4 <= pv \/ pv + 112 <= pc) /\ (pc + 4 <= S \/ S + 5968 <= pc)
  /\ AddrA.img_hi <= bc /\ bc mod 4 = 0 /\ amem_rng bc 4 /\ (bc + 4 <= sp - 16 \/ sp <= bc)
  /\ (bc + 4 <= pv \/ pv + 112 <= bc) /\ (bc + 4 <= S \/ S + 5968 <= bc) /\ (pc + 4 <= bc \/ bc + 4 <= pc).

 
Definition apdA_fp (RNG : footprint) (sp pv S pc bc : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 16) 16 /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 5968 /\ rng RNG (shadow_of S) 746
  /\ rng RNG pc 4 /\ rng RNG (shadow_of pc) 1 /\ rng RNG bc 4 /\ rng RNG (shadow_of bc) 1.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Lemma land7A : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Lemma blt3A : forall r, 4 <= r <= 7 -> bv_lts (Z_to_bv 64 (0 + 3)) (Z_to_bv 64 r) = true.
Proof.
  intros r H. assert (HR : r = 4 \/ r = 5 \/ r = 6 \/ r = 7) by lia.
  destruct HR as [->|[->|[->| ->]]]; vm_compute; reflexivity.
Qed.

 
Lemma shz4_byteA : forall (m : mem) P, P mod 4 = 0 -> 0 <= P -> shz psegs m P 4 ->
  exists r, (r = 0 \/ (P mod 8 = 0 /\ 4 <= r <= 7)) /\ u8ro psegs m (shadow_of P) [Z_to_bv 8 r].
Proof.
  intros m P P4 P0 (r & LAST & U).
  assert (N1 : nshz P 4 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  unfold shz_bytes in U. rewrite N1 in U. cbn [Nat.pred repeat app] in U.
  exists r. split; [| exact U]. unfold shz_last_ok in LAST. Z.div_mod_to_equations. lia.
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma apd_walkA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S pc bc : Z)
    (Q : machine_state -> Prop) (m : mem) (za zf st pend bv : Z) (jp jb : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  apdA_geo sp lo pv S pc bc -> apdA_fp RNG sp pv S pc bc -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
  rw_cells psegs m (S + 40) [C8 (Z_to_bv 64 pend)] -> rw_cells psegs m (S + 5940) [C4 (Z_to_bv 64 bv)] ->
  rw_cells psegs m pc [C4 jp] -> rw_cells psegs m bc [C4 jb] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 5968 -> shz psegs m pc 4 -> shz psegs m bc 4 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> -2 ^ 31 <= bv < 2 ^ 31 -> 0 <= pend < 2 ^ 32 ->
  (forall (m' : mem) (y5 y11 y12 y13 y14 y15 y16 y17 : word),
     munch [(sp - 16, sp); (pc, pc + 4); (bc, bc + 4)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
     stk psegs m' lo sp ->
     rw_cells psegs m' pc [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m' bc [C4 (Z_to_bv 64 bv)] ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 pc) (Z_to_bv 64 bc) x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_DPD) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S pc bc Q m za zf st pend bv jp jb x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC C40 C5940 CPC CBC SZP SZS ZPC ZBC ZA ZF SOK BVR PND K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI
                   & PCI & PC4 & PCM & PCK & PCV & PCS & BCI & BC4 & BCM & BCK & BCV & BCS & PCB).
  

  hide PVA. hide SA. hide PS. hide PCK. hide PCV. hide PCS. hide BCK. hide BCV. hide BCS. hide PCB.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RPC & RPCS & RBC & RBCS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DPD in *.
  destruct (shz4_byteA m pc PC4 ltac:(clear - PCI; lia) ZPC) as (r1 & R1 & UPC). hide R1.
  destruct (shz4_byteA m bc BC4 ltac:(clear - BCI; lia) ZBC) as (r2 & R2 & UBC). hide R2.
  clear ZPC ZBC.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PCM, BCM.
  hide PVM. hide SM. hide PCM. hide BCM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, UPC, UBC, RPCS, RBCS. unfold SHB in SZP, SZS, RPVS, RSS, SHV, UPC, UBC, RPCS, RBCS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unhide PVM; clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (unhide SM; clear - S0 SM; lia).
  assert (PCR : 0 < pc /\ pc + 4 <= 2 ^ 47) by (unhide PCM; clear - PCI PCM; lia).
  assert (BCR : 0 < bc /\ bc + 4 <= 2 ^ 47) by (unhide BCM; clear - BCI BCM; lia).
  assert (SPS : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17592186044416 + 2147450880)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SCS : 2147450880 <= Z.shiftr pc 3 + 2147450880 /\ Z.shiftr pc 3 + 2147450880 + 1 <= 17592186044416 + 2147450880)
    by (clear - PCR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SBS : 2147450880 <= Z.shiftr bc 3 + 2147450880 /\ Z.shiftr bc 3 + 2147450880 + 1 <= 17592186044416 + 2147450880)
    by (clear - BCR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVC := Z.shiftr pc 3 + 2147450880) in *.
  assert (ESVC : id (SVC = Z.shiftr pc 3 + 2147450880)) by reflexivity. clearbody SVC.
  set (SVB := Z.shiftr bc 3 + 2147450880) in *.
  assert (ESVB : id (SVB = Z.shiftr bc 3 + 2147450880)) by reflexivity. clearbody SVB.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; clear - SOK; lia).
   
  assert (DJ1 : pc + 4 <= SVP \/ SVP + 14 <= pc) by (unhide PCM; clear - PCM SPS; lia).
  assert (DJ2 : pc + 4 <= SVS \/ SVS + 746 <= pc) by (unhide PCM; clear - PCM SSS; lia).
  assert (DJ3 : pc + 4 <= SVB \/ SVB + 1 <= pc) by (unhide PCM; clear - PCM SBS; lia).
  assert (DJ4 : pc + 4 <= SVC \/ SVC + 1 <= pc) by (unhide PCM; clear - PCM SCS; lia).
  hide DJ1. hide DJ2. hide DJ3. hide DJ4.
   
  assert (DJB1 : bc + 4 <= SVP \/ SVP + 14 <= bc) by (unhide BCM; clear - BCM SPS; lia).
  assert (DJB2 : bc + 4 <= SVS \/ SVS + 746 <= bc) by (unhide BCM; clear - BCM SSS; lia).
  assert (DJB3 : bc + 4 <= SVC \/ SVC + 1 <= bc) by (unhide BCM; clear - BCM SCS; lia).
  assert (DJB4 : bc + 4 <= SVB \/ SVB + 1 <= bc) by (unhide BCM; clear - BCM SBS; lia).
  hide DJB1. hide DJB2. hide DJB3. hide DJB4.
  assert (LPC : Z.land pc 7 = pc mod 8) by (apply land7A; clear - PCR; lia).
  assert (LBC : Z.land bc 7 = bc mod 8) by (apply land7A; clear - BCR; lia).
  pose proof (munch_refl [(sp - 16, sp); (pc, pc + 4); (bc, bc + 4)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  

   
  zstep. carve_frame 16%nat ST. unhide PVA. unhide SA. unhide PCK. unhide BCK. zstep.
  hide PVA. hide SA. hide PCK. hide BCK.
  zstep. zstep. brF_f K0. clear K0.
   
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
   
  zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
   
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by lia.
   
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a7' t0' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 pc) (Z_to_bv 64 bc)
                 (Z_to_bv 64 (-2)) (Z_to_bv 64 st) (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7)) a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrA.f_deflatePending + 0xd4)) fc None M0 (seg_rom psegs)))
  end.
  { intros a7' t0'.
     
    zstep. brF_f K5. clear K5.
    sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
     
    zstep. zstep. sh_atx ESVS SVS S (S + 5940) 742. sh_rd SZS 742. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false.
    zstep. zstep. replace (Z.shiftr bc 3 + 2147450880) with (SVB + 0) by (unfold id in ESVB; rewrite ESVB; lia).
    pose proof (u8ro_read psegs _ _ _ 0 (Z_to_bv 8 r2) (wa (SVB + 0)) UBC eq_refl ltac:(lia) eq_refl) as RDBC.
    zstep. rewrite (A_flag.sxb_small r2) by (unhide R2; clear - R2; lia). zstep. rewrite (sx32_small bv) by lia. zstep.
     
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAIL2 : forall a7'' : word,
        evtF psegs RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 pc) (Z_to_bv 64 bc)
                   (Z_to_bv 64 bv) (Z_to_bv 64 r2) (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7)) a7''
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrA.f_deflatePending + 0x114)) fc None M1 (seg_rom psegs)))
    end.
    { intros a7''.
      

      unhide BCK. unhide BCV. unhide BCS. unhide PCB. unhide DJB1. unhide DJB2. unhide DJB3. unhide DJB4. zstep.
      hide BCK. hide BCV. hide BCS. hide PCB. hide DJB1. hide DJB2. hide DJB3. hide DJB4. zstep. brF_f K6. clear K6.
      sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 40) 5. sh_rd SZS 5.
      zstep. zstep. if_false.
       
      zstep. zstep. replace (Z.shiftr pc 3 + 2147450880) with (SVC + 0) by (unfold id in ESVC; rewrite ESVC; lia).
      pose proof (u8ro_read psegs _ _ _ 0 (Z_to_bv 8 r1) (wa (SVC + 0)) UPC eq_refl ltac:(lia) eq_refl) as RDPC.
      zstep. rewrite (A_flag.sxb_small r1) by (unhide R1; clear - R1; lia). zstep. zstep.
       
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M2 _) =>
        assert (TAIL3 : forall a3'' : word,
          evtF psegs RNG Q
            (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 pend) (Z_to_bv 64 pc) (Z_to_bv 64 r1)
                     a3'' (Z_to_bv 64 r2) (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7)) a7''
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 (AddrA.f_deflatePending + 0x150)) fc None M2 (seg_rom psegs)))
      end.
      { intros a3''.
         
        zstep. zstep. zstep. zstep.
        assert (E32 : Z.shiftr pend 32 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
        rewrite ?E32.
        change (Z.b2z (0 <? 1) + -1) with 0.
        change (0 mod 18446744073709551616) with 0.
        rewrite ?Z.lor_0_l.
         
        unhide PCK. unhide PCB. zstep. hide PCK. hide PCB. zstep.
        change (Z.land 0 18446744073709551611) with 0.
        zstep. zstep. release_frame FR ST sp.
        zstep.
        apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
        eapply K; try eassumption.
        eapply A_dkitF.rt_cellsA_hiW; [exact RT | eassumption | eassumption |].
        repeat (apply Forall_cons; [cbn [fst]; lia|]). apply Forall_nil. }
      unhide R1. destruct R1 as [E1|(P8 & R1)].
      - subst r1. brF_f K7. clear K7. apply TAIL3.
      - brF_t K7. clear K7. zstep. zstep. zstep. rewrite LPC, P8, (blt3A r1 R1). apply TAIL3. }
    unhide R2. destruct R2 as [E2|(B8 & R2)].
    - subst r2. brF_f K6. clear K6. apply TAIL2.
    - brF_t K6. clear K6. zstep. zstep. zstep. rewrite LBC, B8, (blt3A r2 R2). apply TAIL2. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  -  
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_f K7. clear K7.
    zstep. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  -  
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_t K6. clear K6. apply TAIL.
Qed.

End Walk.
