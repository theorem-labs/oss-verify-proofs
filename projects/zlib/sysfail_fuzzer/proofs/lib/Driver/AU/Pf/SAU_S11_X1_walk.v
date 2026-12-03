(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeSF6a AsanSetShF6a FrameFreeOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA ArmKeepKitSAU ArmFreeKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_S11_X_walk SAU_S11_XR_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation FKBo c F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c)).
#[local] Abbreviation fflag := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag.

Definition SAU_TR_XMAGIC : Z := 1172321806.



Definition sau_x_ws (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (SHV FRA SP : Z) : list (Z * Z) :=
  [(SHV, SHV + 81); (FRA, FRA + 8); (fflag L 5 FRA, fflag L 5 FRA + 1); (shadow_of FRA, shadow_of FRA + 256);
   (SP - 4096, SP); (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))].

Section TrX1S.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
#[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
Hypothesis SFREE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameFreeOccA.stack_free_occ6a AHEAPa 5.

Lemma SAU_tr_X1 : forall (RNG : footprint) (Q : machine_state -> Prop) (S1 GP SPE V FB RV SHV FRA : Z)
    (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
    (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (hdr : word) (s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
   
  ATOP + 4096 + 4096 <= S1 -> S1 + 448 <= SPE -> SPE <= S1 + 464 -> SPE <= 2^47 ->
  S1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
  0 <= fflag L 5 FRA -> fflag L 5 FRA + 1 <= FRA -> FRA mod 32 = 0 -> FRA + 2048 <= S1 - 4096 ->
  SHV = shadow_of FRA + 4 -> 0 <= shadow_of FRA -> shadow_of FRA + 256 <= shadow_of (S1 - 4096) ->
   
  (FRA + 2048 <= shadow_of FRA \/ shadow_of S1 <= FRA) ->
  shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= shadow_of S1 -> shadow_of S1 + 1 <= S1 - 4096 ->
   
  rw_cells psegsAUS m (S1 + 48) [C8 (Z_to_bv 64 FRA); C8 (Z_to_bv 64 FRA); C8 (Z_to_bv 64 SHV)] ->
  rw_cells psegsAUS m FRA [C8 hdr] ->
  rw_cells psegsAUS m (FRA + 2040) [C8 (Z_to_bv 64 (fflag L 5 FRA))] ->
  rw_cells psegsAUS m (SPE - 104) (sau_saves_cells s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m SHV 81 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m -> mem_inv psegsAUS m ->
  AHEAPa L RNG st (LB ++ [FKBo 5 FRA]) m ->
  stk_shz0 psegsAUS m S1 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (S1 - 4096) 4096 ->
   
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG SHV 81 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
  rng RNG (S1 - 4096) 4096 -> rng RNG S1 272 -> rng RNG FRA 2048 -> rng RNG (SPE - 104) 104 ->
  (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     munch (sau_x_ws L SHV FRA S1) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk_shz0 psegsAUS m' S1 4096 ->
     AHEAPa L RNG st LB m' ->
     u8ro psegsAUS m' (shadow_of FRA) (repeat (Z_to_bv 8 245) (Z.to_nat 256)) ->
     rw_cells psegsAUS m' FRA [C8 (Z_to_bv 64 SAU_TR_XMAGIC)] ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR s1 (Z_to_bv 64 SPE) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) t0 t1 t2 s8 s9 (Z_to_bv 64 RV)
                a1 a2 a3 a4 a5 a6 a7 s18 s19 s20 s21 s22 s23 s24 s25
                s26 s27 t3 t4 t5 t6)
           F (ret_pc s1) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q (MS (xregs0SAU S1 GP SPE V FB RV x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
                            F (Z_to_bv 64 SAU_X1) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros AS1 SPE1 SPE2 SPE3 STOP FL0 FL1 FR64 FRH ESHV SH0 SHB1 SHD SSW SSB SL HD FLC SAV MP RTM MI HP SZS MAPS
    RIMG RSV RFK RSTK RSL RFR RSAV K.
  unfold xregs0SAU, SAU_X1 in *.
  pose proof (@ATOP_lo rc) as AL.
  unfold stk_shz0, shz0 in SZS.
  unfold sau_saves_cells in SAV.
   
  replace (SPE - 104) with (SPE + -104) in SAV by lia.
  pose proof (munch_refl (sau_x_ws L SHV FRA S1) m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(SHV, SHV + 81); (FRA, FRA + 8)] m) as MUs.
  unfold sau_x_ws in MU.
   
  zstep. zstep. zstep.
  call (setshA_spec _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanSetShF6a.set_shadow_f8_run6aF RNG
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ SHV 81).
  all: lazymatch goal with
       | |- _ = _ => reflexivity
       | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MP
       | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset _ => exact RTM
       | |- mem_inv _ _ => exact MI
       | |- rng _ _ _ => first [exact RIMG| exact RSV]
       | |- ExecF.evtF _ _ _ _ => idtac
       | |- ?G => first [ lia | (idtac "UNSOLVED-F8" G; fail 1) ]
       end.
   
  assert (HNS : Z.of_nat (length (repeat (Z_to_bv 8 0) (nshz (S1 - 4096) 4096))) = Z.of_nat (nshz (S1 - 4096) 4096))
    by (rewrite repeat_length; reflexivity).
  zstep. zstep. zstep. zstep. zstep. zstep.
  brF_f KB.
   
  zstep. zstep.
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
    assert (HPk : AHEAPa L RNG st (LB ++ [FKBo 5 FRA]) mk);
    [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MUs| exact WM|];
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd];
      [ right; right; right; right; exists 5, FRA, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5);
        split; [apply in_or_app; right; left; reflexivity|];
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048;
        rewrite ESHV; unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia
      | left; right; right; exists 5, FRA, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5);
        split; [apply in_or_app; right; left; reflexivity|];
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048; lia ]
    | ];
    assert (MAPk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mk (S1 - 4096) 4096)
      by (intros xx Hxx; rewrite MUs; [apply MAPS; exact Hxx| cbn [outside]; repeat split; try exact I; lia])
  end.
  clear MUs.
  call (sfreeA_spec AI SFREE RNG L st LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 FRA).
  all: lazymatch goal with
       | |- _ = _ => reflexivity
       | |- AHEAPa _ _ _ _ _ => exact HPk
       | |- mem_inv _ _ => eassumption
       | |- rw_cells _ _ _ _ => eassumption
       | |- stk_shz0 _ _ _ _ => unfold stk_shz0, shz0; eassumption
       | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MAPk
       | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng _ _ => exact RFK
       | |- rng _ _ _ => first [exact RIMG| exact RSTK]
       | |- ExecF.evtF _ _ _ _ => idtac
       | |- ?G => first [ lia | (idtac "UNSOLVED-SF" G; fail 1) ]
       end.
   
  zstep. zstep. zstep.
  do 13 zstep.
  zstep. zstep.
  eapply K; try eassumption.
  all: lazymatch goal with
       | |- stk_shz0 _ _ _ _ => unfold stk_shz0, shz0; eassumption
       | |- ?G => idtac "UNSOLVED-K" G
       end.
Qed.
End TrX1S.
