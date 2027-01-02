(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShzArithA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeF6a ImplAKit AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_zallocA ArmKeepKitSA ZLiftSplitA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA A_ir2Stmt A_i2Stmt A_hookStmt A_hookStmtS A_irStmt A_iinitStmt A_i2F A_irF A_hookFS A_i2ModelA A_initRepA ZiInitCellA A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_i2wKitA A_i2wKeepA A_i2wSrepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
From Ltac2 Require Ltac2.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 



Module I2wArith.
  Import Ltac2.Ltac2.
  Ltac2 is_arith (t : constr) : bool :=
    lazy_match! t with
    | @eq Z _ _ => true
    | @eq nat _ _ => true
    | @eq N _ _ => true
    | @eq positive _ _ => true
    | Z.le _ _ => true
    | Z.lt _ _ => true
    | Z.ge _ _ => true
    | Z.gt _ _ => true
    | le _ _ => true
    | lt _ _ => true
    | _ /\ _ => true
    | _ \/ _ => true
    | ~ _ => true
    | _ => false
    end.
  

  Ltac2 run () : unit :=
    Control.once (fun () =>
      Control.enter (fun () =>
        List.iter (fun (p : ident * constr option * constr) =>
                     let (h, _, t) := p in
                     if is_arith t then ()
                     else Control.once (fun () => Control.plus (fun () => Std.clear [h]) (fun _ => ())))
                  (List.rev (Control.hyps ())))).
End I2wArith.
Local Ltac arith_only := idtac; ltac2:(I2wArith.run ()).


Local Ltac nodisj := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac dlia := first [ solve [ nodisj; lia ] | lia ].
Local Ltac alia := arith_only; Z.div_mod_to_equations; dlia.
Local Ltac asplit := arith_only; Z.div_mod_to_equations; repeat split; try exact I; dlia.


Local Ltac flia := arith_only; dlia.
 
Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.
 
Local Ltac tr3 X m' MU WM := match type of X with rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_3" in
  assert (Y : rw_cells sg m' a cs)
    by (eapply rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [disjoint_from fst snd cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          repeat split; try exact I; lia]) end.
Local Ltac tr4 X m' MU WM := match type of X with rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_4" in
  assert (Y : rw_cells sg m' a cs)
    by (eapply rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [disjoint_from fst snd cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK;
          rewrite ?Z.shiftr_div_pow2 by lia; asplit]) end.
 
Local Ltac tr3s X m' MU WM := match type of X with rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_3" in
  assert (Y : rw_cells sg m' a cs)
    by (eapply rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [disjoint_from fst snd cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK;
          rewrite ?Z.shiftr_div_pow2 by lia; asplit]) end.
 
Local Ltac ung H F a :=
  apply unglueA in H; destruct H as [F H]; cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by lia] end.
 
Local Ltac zrecast H := eapply Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| cbn; reflexivity
                                                           | cbn; reflexivity].
 
Local Ltac gl X := eapply glueA; [at_addr X| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
 
Local Ltac crange b0 Hb0 PB1 PB2 p A :=
  try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK;
  first [ left; left; flia
        | right; left; exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (32 + 1 * 7176));
          split; [left; reflexivity| cbn; flia]
        | right; left; exists (to_ablock b0);
          split; [apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hb0| cbn; flia]
        | right; right; left;
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK;
          rewrite !Z.shiftr_div_pow2 by lia; alia ].
 
Local Ltac outK := cbn [outside fst snd]; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK;
             rewrite ?Z.shiftr_div_pow2 by lia; asplit.
 
Local Ltac trH X m' AI PR b0 Hb0 := match type of X with rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_5" in
  assert (Y : rw_cells sg m' a cs)
    by (eapply (hpres_rw_cellsA AI _ _ (fun _ => False)); [let a := fresh in let Ha := fresh in let HC := fresh in
                                                              intros a Ha HC _; exact (PR a Ha HC)| exact X|];
        intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
        split; [right; right; left; exists (to_ablock b0);
                split; [apply in_or_app; left; apply in_map; exact Hb0| cbn; lia]| intros []]) end.

Section I2wA2.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.asan_memset_run6aF.

  

  Lemma inflateInit2_A_seg2 :
    forall
      (L : ABase.alayout)
    (RNG : footprint)
    (d : DS)
    (s : PStateA)
    (LB : list ablk3)
    (LBL : list ablk3)
    (FK : list ablock)
    (HA : Z → option Z)
    (m : mem)
    (ra : word)
    (gp : word)
    (s0 : word)
    (s1 : word)
    (s2 : word)
    (s3 : word)
    (s4 : word)
    (s5 : word)
    (s6 : word)
    (s7 : word)
    (s8 : word)
    (s9 : word)
    (s10 : word)
    (s11 : word)
    (FR : bvmap 5 word)
    (fc : bv 32)
    (lo : Z)
    (pv : Z)
    (wb : Z)
    (HP : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m)
    (SCH : 0 <= d_sched32 d < 2 ^ 32)
    (AN0 : 0 <= d_alloc_n d)
    (AN1 : d_alloc_n d + 1 < 2 ^ 31)
    (spZ : Z)
    (LOA : ATOP + 4096 <= lo)
    (LOH : 17594333495296 <= lo)
    (LOS : lo + (112 + 8192) <= spZ)
    (SPT : spZ <= ABase.al_top L)
    (SP16 : spZ mod 16 = 0)
    (SZ0 : stk_shz0 psegsAS m spZ (112 + 8192))
    (RA2 : bv_unsigned ra mod 2 = 0)
    (FRM0 : frm0 fc)
    (vk : Z)
    (VKR : 0 <= vk < 256)
    (PV8 : pv mod 8 = 0)
    (PV0 : 0 < pv)
    (PVR : amem_rng pv 112)
    (PVI : AddrAS.img_hi <= pv)
    (PVS : pv + 112 <= lo ∨ spZ <= pv)
    (b0 : ablk3)
    (Hb0 : In b0 (LB ++ LBL))
    (PB1 : b0.1.2 <= pv)
    (PB2 : pv + 112 <= b0.1.2 + b0.2)
    (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
    (AL : 140735332483072 <= ATOP)
    (AH : ATOP <= 140737479966720)
    (TOP47 : ABase.al_top L <= 2 ^ 47)
    (NZP : Z.of_nat (nshz pv 112) = 14)
    (GEO : A_i2Stmt.ai2A_geo spZ lo pv)
    (jk : list byte)
    (b : Prog.blk)
    (gr : Z → Z)
    (d1 : DS)
    (st1 : PStateA)
    (RNG1 : footprint)
    (FPLE1 : ITreeAU2.fp_le RNG RNG1)
    (t0' : word)
    (t1' : word)
    (t2' : word)
    (a1' : word)
    (a2' : word)
    (a3' : word)
    (a4'' : word)
    (a5'' : word)
    (a6'' : word)
    (a7' : word)
    (t3' : word)
    (t4' : word)
    (t5' : word)
    (t6' : word)
    (m2 : mem)
    (p : aptrA)
    (ED1 : d1 = sd_alloc_n (sd_blocks d ([(b, (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1)))
    (EB : b = Z.to_N (d_alloc_n d))
    (A : Z)
    (HP2 : AHEAPa L RNG1 (psa_m st1) ([{| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := 32 + 1 * 7176 |}] ++ map to_ablock (LB ++ LBL) ++ FK) m2)
    (PSO : psa_so st1 = psa_so s)
    (AEF2 : aef_cells psegsAS PAEF_BLOCK PAEF_EXT m2 d1)
    (MI2 : mem_inv psegsAS m2)
    (ST2 : stk psegsAS m2 lo (spZ - 112))
    (RT2 : RtCellsA.rt_cellsA m2)
    (FRM2 : rw_cells psegsAS m2 (spZ - 112) [CB 8 jk; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    (FP1 : A_i2Stmt.ai2A_fp RNG1 spZ pv)
    (USP : bv_unsigned (wz spZ) = spZ)
    (UZA : ret_pc (wz A_i2Stmt.A_I2_RA_ZA) = wz A_i2Stmt.A_I2_RA_ZA)
    (KEEP2 : ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a → ¬ A_i2wStmt.i2wX pv a → m2 (wa a) = m (wa a) ∧ (wview psegsAS m (wa a) ≠ None → wview psegsAS m2 (wa a) ≠ None))
    (SZ02 : stk_shz0 psegsAS m2 spZ (112 + 8192))
    (ZS0_2 : rw_cells psegsAS m2 pv [CB 48 (repeat (Z_to_bv 8 0) 48)])
    (ZSW_2 : rw_cells psegsAS m2 (pv + 48) (A_iinitStmt.aii_strm 0 0 AddrAS.f_fa_zalloc_hook AddrAS.f_fa_zfree_hook 0))
    (ZS88_2 : rw_cells psegsAS m2 (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)])
    (body : list byte)
    (S : Z)
    (ES : S = A + 32)
    (BODY : rw_cells psegsAS m2 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body])
    (NB : 1 <= 32 + 1 * 7176 <= ABase.AREQMAX)
    (ABK : AddrAS.img_hi <= A ∧ A + (32 + 1 * 7176) <= 2147446784 ∨ 17594333495296 <= A ∧ A + (32 + 1 * 7176) <= ATOP)
    (N0 : 0 <= 32 + 1 * 7176)
    (ATP : A + (32 + 1 * 7176) <= ATOP)
    (A16 : A mod 16 = 0)
    (WRA : wr_at AImg.asegs m2 A (32 + 1 * 7176))
    (CHK : ∃ ch : AsanCtrl.achunk, AsanCtrl.a_live (psa_m st1) !! p = Some ch ∧ AsanCtrl.chunk_size ch = 32 + 1 * 7176 ∧ (AsanCtrl.is_primary (32 + 1 * 7176) = false → A = AsanCtrl.chunk_user_beg ch))
    (RRG : ∃ RLO RHI : Z, RLO mod 4096 = 0 ∧ RHI mod 4096 = 0 ∧ RLO + 64 <= A ∧ A + (32 + 1 * 7176) + 64 <= RHI ∧ rng RNG1 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)) ∧ wr_at AImg.asegs m2 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)))
    (APV : pv + 112 <= A ∨ A + 7208 <= pv)
    (LBODY : length body = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
    (PVR' : 0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47)
    (SHS : shz0 psegsAS m2 S 7176)
    (SHZ2 : shz0 psegsAS m2 pv 112)
    (AWS : Callee6a.asan_win m2 (S + 8) (7176 - 8))
    (STA : A_i2Stmt.ai2A_state RNG1 spZ pv S)
    (SZH2 : stk_shz0 psegsAS m2 (spZ - 112) (144 + Callee6a.AM_STK))
    (BLK0 : ∃ RLO RHI : Z, RLO mod 4096 = 0 ∧ RHI mod 4096 = 0 ∧ RLO + 64 <= b0.1.2 ∧ b0.1.2 + b0.2 + 64 <= RHI ∧ rng RNG1 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)) ∧ wr_at psegsAS m2 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)))
    (WRA0 : wr_at psegsAS m2 b0.1.2 b0.2)
    (NEWX : ∀ a : Z, A <= a < A + 7208 → ¬ AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a)
    (OKB : A_i2ModelA.ir2_okb wb = true)
    (OK : A_ir2Stmt.ir2_ok wb)
    (WRR : 0 <= A_ir2Stmt.ir2_wrap wb <= 7)
    (WR : 0 <= A_ir2Stmt.ir2_bits wb <= 15),
      evtF psegsAS RNG1 (A_i2wStmt.i2w_postA AI ra (wz spZ) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv m (Some (A_i2ModelA.init_st2A gr b (A_ir2Stmt.ir2_wrap wb) (A_ir2Stmt.ir2_bits wb)), zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := if A_ir2Stmt.ir2_wrap wb =? 0 then 0 else Z.land (A_ir2Stmt.ir2_wrap wb) 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK, sd_alloc_n d1 (d_alloc_n d1)) st1 RNG1) (MS (mkR (wz A_i2Stmt.A_I2_RA_ZA) (wz (spZ - 112)) gp (wz RATP_A) t0' t1' t2' (wz (pv + 80)) (wz (pv + 72)) (wz S) a1' a2' a3' a4'' a5'' a6'' a7' s2 (wz pv) (wz (pv + 64)) s5 (wz SHB) (wz (shadow_of (pv + 72))) (wz (shadow_of (pv + 80))) s9 (wz (shadow_of (pv + 64))) (wz wb) t3' t4' t5' t6') FR (wz A_i2Stmt.A_I2_RA_ZA) fc None m2 (seg_rom psegsAS)).
  Proof.
    intros L RNG d s LB LBL FK HA m ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo pv wb HP SCH AN0 AN1 spZ LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 vk VKR PV8 PV0 PVR PVI PVS b0 Hb0 PB1 PB2 WBR AL AH TOP47 NZP GEO jk b gr d1 st1 RNG1 FPLE1 t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' m2 p ED1 EB A HP2 PSO AEF2 MI2 ST2 RT2 FRM2 FP1 USP UZA KEEP2 SZ02 ZS0_2 ZSW_2 ZS88_2 body S ES BODY NB ABK N0 ATP A16 WRA CHK RRG APV LBODY PVR' SHS SHZ2 AWS STA SZH2 BLK0 WRA0 NEWX OKB OK WRR WR.
    eapply (A_i2F.ai2A_zaS_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
              RNG1 FR fc spZ lo pv S wb _ m2 0 AddrAS.f_fa_zalloc_hook AddrAS.f_fa_zfree_hook 0 body jk
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [ exact GEO| exact FP1| exact STA| exact ST2| exact MI2| exact RT2| exact SZH2| exact FRM2| exact ZSW_2
      | exact SHZ2| lia| lia| reflexivity| lia| exact WBR| exact BODY| exact LBODY| exact SHS| exact AWS
      | intros NOK; exfalso; exact (NOK OK)| ].
    intros _ m3 t0x t1x t2x a1 a2 a3 a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 SC SHS3.
    cbv [A_iinitStmt.II_STATE_SIZE] in MU3, SHS3.
     
    destruct (z48_cellsA m2 pv ZS0_2) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40).
    destruct (z24_cellsA m2 (pv + 88) ZS88_2) as (Z88 & Z96 & Z104).
    tr3s Z0 m3 MU3 WM3. tr3s Z8 m3 MU3 WM3. tr3s Z16 m3 MU3 WM3. tr3s Z24 m3 MU3 WM3. tr3s Z32 m3 MU3 WM3.
    tr3s Z40 m3 MU3 WM3. tr3s Z88 m3 MU3 WM3. tr3s Z96 m3 MU3 WM3. tr3s Z104 m3 MU3 WM3.
    destruct (aii_cellsA m3 (pv + 48) 0 S AddrAS.f_fa_zalloc_hook AddrAS.f_fa_zfree_hook 0 ZSW3)
      as (W48 & W56 & W64 & W72 & W80).
    

    pose proof SC as SCf.
    unfold A_i2Stmt.ai2_fresh, A_i2Stmt.ai2_z in SC.
    ung SC F0 (S + 8). ung SC F8 (S + 12). ung SC F12 (S + 16). ung SC F16 (S + 20). ung SC F20 (S + 24).
    ung SC F24 (S + 64). ung SC F64 (S + 68). ung SC F68 (S + 72). ung SC F72 (S + 168). ung SC F168 (S + 808).
    ung SC F808 (S + 1384). ung SC F1384 (S + 4272). ung SC F4272 (S + 7160).
    assert (F12c : rw_cells psegsAS m3 (S + 12) [C4 (Z_to_bv 64 0)]) by zrecast F12.
    assert (F24c : rw_cells psegsAS m3 (S + 24)
                     [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 12 (repeat (Z_to_bv 8 0) 12);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]) by zrecast F24.
    assert (F72c : rw_cells psegsAS m3 (S + 72)
                     [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 12 (repeat (Z_to_bv 8 0) 12);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 0)])
      by zrecast F72.
    assert (F7160c : rw_cells psegsAS m3 (S + 7160)
                       [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 8 (repeat (Z_to_bv 8 0) 8)]) by zrecast SC.
     
    ung F24c H24 (S + 28). ung F24c H28 (S + 32). ung F24c H32 (S + 36). ung F24c H36 (S + 48).
     
    ung F72c G72 (S + 76). ung F72c G76 (S + 80). ung F72c G80 (S + 84). ung F72c G84 (S + 88). ung F72c G88 (S + 96).
    ung F72c G96 (S + 104). ung F72c G104 (S + 108). ung F72c G108 (S + 120). ung F72c G120 (S + 128).
    ung F72c G128 (S + 136). ung F72c G136 (S + 160).
     
    ung F7160c H7160 (S + 7164). ung F7160c H7164 (S + 7168).
     
    assert (BWP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m3 (pv + 40) 16
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG1 (pv + 40) 16).
    { destruct BLK0 as (RLO & RHI & RL0 & RH0 & RLA & RHA & RRNG & RWR).
      apply (blk_winA RNG1 m3 (pv + 40) 16 RLO RHI RL0 RH0); [lia| lia| lia| lia| lia| | exact RRNG| ].
      - unfold amem_rng, HIGHMEM_LO, SHB. lia.
      - eapply wr_at_transport; [exact RWR| exact WM3]. }
     
    assert (SZ3' : stk_shz0 psegsAS m3 spZ (112 + 8192)).
    { eapply (stk_shz0_patchA _ m2 m3 spZ (112 + 8192) 112
                (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK) SZ02 MU3 SZH3);
        try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK; alia).
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in Hx. outK. }
     
    eapply evtF_cut; cycle 1.
    { intros ms' HX. exact HX. }
    eapply (A_irF.airA_ok MSETF RNG1 FR fc (spZ - 112) lo pv S _ m3 0 0 0 AddrAS.f_fa_zalloc_hook AddrAS.f_fa_zfree_hook 0
              0 0 16180 0 (A_ir2Stmt.ir2_wrap wb) 0 0 0 0 0 0 0 0 0 0 0 0
              (A_ir2Stmt.ir2_wrap wb) (A_ir2Stmt.ir2_bits wb) (A_ir2Stmt.ir2_bits wb) 0 0 0 0).
    - unfold A_irStmt.airA_geo, amem_rng, HIGHMEM_LO, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.
      asplit. 
    - unfold A_irStmt.airA_fp. pose proof FP1 as (FA1 & FA2 & FA3 & FA4).
      pose proof STA as (_ & _ & _ & _ & _ & _ & FA5 & FA6 & _).
      refine (conj FA1 (conj _ (conj FA3 (conj FA4 (conj FA5 FA6))))).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FA2| |];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK; lia.
    - exact ST3.
    - exact MI3.
    - exact RT3.
    - unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in SZH3 |- *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m3 (spZ - 112 - (144 + 4096)) (144 + 4096));
        [lia| lia| lia| lia| lia| exact SZH3].
    - exact (proj2 BWP).
    - unfold A_irStmt.airA_cells.
      split; [exact Z16_3|].
      split; [gl Z40_3; gl W48; gl W56; gl W64; gl W72; gl W80; at_addr Z88_3|].
      split; [at_addr Z96_3|].
      split; [exact SHZ3|].
      split; [exact (proj1 BWP)|].
      split.
      { unfold A_irkStmt.airk_state0.
        split; [gl F0; gl F8; gl F12c; at_addr F16|].
        split; [gl H24; gl H28; at_addr H32|].
        split; [at_addr F24c|].
        split; [gl G96; at_addr G104|].
        split; [gl G120; at_addr G128|].
        split; [at_addr F72c| gl H7160; at_addr H7164]. }
      split; [at_addr F20|].
      split; [gl F64; gl F68; gl G72; gl G76; at_addr G80|].
      split; [at_addr G88| exact SHS3].
    - unfold A_irStmt.airA_vals. repeat split; lia.
    - left. reflexivity.
    - intros m4 t0y t1y t2y b1 b2 b3 b4 b5 b6 b7 t3y t4y t5y t6y MU4 WM4 MI4 RT4 ST4 SZ4
             (TI4 & TO4 & AD4 & SP4 & AS4 & RQ4 & W644 & W884 & SS4).
      cbv beta.
       
      assert (STK4 : stk_shz0 psegsAS m4 spZ (112 + 8192)).
      { replace (spZ - 112 - 144) with (spZ - 256) in SZ4 by lia.
        eapply (stk_shz0_patchA _ m3 m4 spZ (112 + 8192) 256
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK SZ3' MU4 SZ4);
          try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK; alia).
        intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in Hx. outK. }
       
      unfold A_i2Stmt.ai2A_frame in FRM3. tr4 FRM3 m4 MU4 WM4.
      assert (UIR : ret_pc (wz A_i2Stmt.A_I2_RA_IR) = wz A_i2Stmt.A_I2_RA_IR)
        by (apply ret_pc_even; unfold A_i2Stmt.A_I2_RA_IR; try split; vm_compute; congruence).
      rewrite UIR.
      eapply (A_i2F.ai2A_ir_ok RNG1 FR fc spZ lo pv _ m4 jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact GEO| exact FP1| exact ST4| exact MI4| exact FRM3_4|].
      intros STF.
       
      unfold A_i2wStmt.i2w_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
      do 14 eexists. exists FR, fc, m4, [(b, (p, 32 + 1 * 7176))], [(p, A, 32 + 1 * 7176)].
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [subst d1; reflexivity|].
      split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
      split.
      { intros b' Hb'. cbn [map fst In] in Hb'. destruct Hb' as [<-|[]]. rewrite EB. subst d1. cbn [d_alloc_n sd_alloc_n].
        rewrite m32_smallA by lia. rewrite Z2N.id by lia. lia. }
      split; [cbn [map fst]; constructor; [intros []| constructor]|].
      split; [cbn; repeat split|].
      split.
      {  
        assert (HP3 : AHEAPa L RNG1 (psa_m st1)
                        ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                         ++ map to_ablock (LB ++ LBL) ++ FK) m3).
        { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
          repeat (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). apply Forall_nil. }
        assert (HP4 : AHEAPa L RNG1 (psa_m st1)
                        ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                         ++ map to_ablock (LB ++ LBL) ++ FK) m4).
        { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HP3 MU4 WM4 _).
           
          do 4 (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]).
          do 4 (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]).
          do 4 (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]).
          repeat (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). apply Forall_nil. }
        refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP4).
        rewrite !map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle. }
      split; [exact PSO|].
      split.
      { eapply aef_cells_munchA; [eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|]| exact MU4| exact WM4|].
        - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK. rewrite ?Z.shiftr_div_pow2 by lia.
          asplit.
        - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK. rewrite ?Z.shiftr_div_pow2 by lia.
          asplit. }
      split; [exact MI4|]. split; [exact RT4|]. split; [exact STF|].
      split; [unfold A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK; exact STK4|].
      split.
      { 

        intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
        split; [| intros X; apply WM4, WM3, W2, X].
        pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
        assert (NA : ~ (A <= a < A + 7208)) by (intros R; exact (NEWX a R HC)).
        assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
        assert (SZ0' : shz0 psegsAS m (spZ - 8304) 8304) by exact SZ0.
        assert (STK4' : shz0 psegsAS m4 (spZ - 8304) 8304) by exact STK4.
        destruct (Z_le_gt_dec (shadow_of (spZ - 8304)) a) as [L1|L1];
          [destruct (Z_lt_ge_dec a (shadow_of spZ)) as [L2|L2]|].
        - assert (AI0 : AddrAS.img_hi <= a < 2^64)
            by (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia; alia).
          rewrite (shz0_byteA m4 _ _ a STK4'), (shz0_byteA m _ _ a SZ0'); [reflexivity| | exact AI0| | exact AI0];
            rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by lia;
            unfold shadow_of, SHB in L1, L2 |- *;
            repeat rewrite Z.shiftr_div_pow2 in L1 by lia; repeat rewrite Z.shiftr_div_pow2 in L2 by lia;
            repeat rewrite Z.shiftr_div_pow2 by lia; alia.
        - unfold shadow_of, SHB in L1, L2. rewrite Z.shiftr_div_pow2 in L1 by lia. rewrite Z.shiftr_div_pow2 in L2 by lia.
          transitivity (m3 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU4 Ha); outK|].
          transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2].
        - unfold shadow_of, SHB in L1. rewrite Z.shiftr_div_pow2 in L1 by lia.
          transitivity (m3 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU4 Ha); outK|].
          transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2]. }
      split; [cbv [zr_rc zret0 Z_OK]; lia|].
      cbn [zr_rc zr_strm zret0].
      split; [reflexivity|].
      split.
      { cbn [map fst]. unfold LibRepA.inf_blksA. rewrite A_i2ModelA.init_st2A_self, A_i2ModelA.init_st2A_wblk.
        cbn [LibRepA.oblkA app]. apply Permutation_refl. }
      split.
      { 

        assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                               \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m4 (Mem.wa x) = m3 (Mem.wa x)).
        { intros x Hx. assert (X0 : 0 <= x < 2^64) by lia. apply (munch_keepA _ _ _ _ MU4 X0); outK. }
        destruct (A_initRepA.init_rep2A m3 m4 S pv b gr (A_ir2Stmt.ir2_wrap wb) (A_ir2Stmt.ir2_bits wb)
                    ltac:(lia) ltac:(lia) SCf AG ltac:(lia) ltac:(lia) ltac:(lia) AS4 RQ4 W644 W884)
          as (IS1 & IS2 & IS3 & IS4 & IS5).
        unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
        exists (A_i2ModelA.init_st2A gr b (A_ir2Stmt.ir2_wrap wb) (A_ir2Stmt.ir2_bits wb)).
        split; [apply A_i2ModelA.seqr_init2A; lia|].
        exists S, 0, 0. unfold ZiRepA.srep_infA_at_hz.
        split.
        { 

          ung TO4 T40 (pv + 56). ung TO4 T56 (pv + 64). ung TO4 T64 (pv + 72). ung TO4 T72 (pv + 80).
          ung TO4 T80 (pv + 88).
          destruct (z16_cellsA m4 (pv + 40) T40) as [T40' T48].
          tr4 Z0_3 m4 MU4 WM4. tr4 Z8_3 m4 MU4 WM4. tr4 Z24_3 m4 MU4 WM4. tr4 Z32_3 m4 MU4 WM4. tr4 Z104_3 m4 MU4 WM4.
          assert (LA : 0 <= Z.land (A_ir2Stmt.ir2_wrap wb) 1 <= 1)
            by (pose proof (Z.land_ones (A_ir2Stmt.ir2_wrap wb) 1 ltac:(lia)) as E; change (Z.ones 1) with 1 in E; rewrite E;
                pose proof (Z.mod_pos_bound (A_ir2Stmt.ir2_wrap wb) (2^1) ltac:(lia)); lia).
          unfold ZRepA.zsrepA. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.HKA_FA zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
          unfold A_hookStmtS.A_FA_ZALLOC, A_hookStmtS.A_FA_ZFREE.
          split; [at_addr T56|]. split; [at_addr T64|]. split; [at_addr T72|]. split; [at_addr T80|].
          split; [at_addr TI4|]. split; [at_addr T40'|]. split; [at_addr TO4|]. split; [at_addr AD4|].
          split; [exists 0; split; [unfold ZiRepA.zmsg_infA; left; split; reflexivity| at_addr T48]|].
          split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
                  split; [at_addr Z0_3_4| split; [at_addr Z8_3_4| split; [at_addr Z24_3_4| split; [at_addr Z32_3_4| at_addr Z104_3_4]]]]|].
          destruct (A_ir2Stmt.ir2_wrap wb =? 0); repeat split; lia. }
        split; [rewrite A_i2ModelA.init_st2A_head; exact eq_refl|].
        split; [exact IS1|]. split; [exact IS2|]. split; [exact IS3|]. split; [exact IS4|].
        split; [intros H0; exfalso; apply H0; reflexivity|].
        split; [exact IS5|].
        split.
        { unfold ZiRepA.isk_blocksA. rewrite A_i2ModelA.init_st2A_self, A_i2ModelA.init_st2A_wblk. split; [| reflexivity].
          unfold ZRepA.grant_atA. exists (p, A, 32 + 1 * 7176).
          split; [cbn [LibRepA.bmapA app]; rewrite N.eqb_refl; reflexivity|].
          cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA]. cbv [A_hookStmt.HOOK_HDR_A A_hookStmtS.HOOK_HDR_A ZiRepA.IS_SIZE_A ISLayout.isl_SIZE]. lia. }
        split.
        { unfold ZiRepA.isk_wrA. cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
          split; [| split; [intros H0; exfalso; apply H0; reflexivity|]].
          - eapply wr_at_transport; [eapply wr_at_transport; [| exact WM3]| exact WM4].
            change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs with psegsAS in WRA. destruct WRA as (W0 & W1 & W).
            split; [lia|]. split; [lia|]. intros i Hi. replace (S + i) with (A + (32 + i)) by lia. apply W. lia.
          - eapply wr_at_transport; [eapply wr_at_transport; [| exact WM3]| exact WM4].
            destruct WRA0 as (W0 & W1 & W).
            split; [lia|]. split; [lia|]. intros i Hi. replace (pv + i) with (snd (fst b0) + (pv - snd (fst b0) + i)) by lia.
            apply W. lia. }
        split; [unfold ZiRepA.isk_apartA; cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE];
                split; [lia| intros H0; exfalso; apply H0; reflexivity]|].
        split.
        { unfold ZiRepA.isk_invA. rewrite A_i2ModelA.init_st2A_wblk, A_i2ModelA.init_st2A_wsize.
          cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
          split; [clear - ES A16; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|]. split; [unfold amem_rng, HIGHMEM_LO, SHB; lia|].
          split; [lia|]. split; [exact PVR|]. split; [split; intros _; reflexivity|].
          split; [intros H0; exfalso; apply H0; reflexivity|]. split; [left; reflexivity|].
          split; intros H0; exfalso; apply H0; reflexivity. }
        unfold ZiRepA.isk_shA. split; [exact SP4| split; [exact SS4| intros H0; exfalso; apply H0; reflexivity]]. }
      split; [apply A_i2ModelA.init_st2A_head| apply car_init2A; exact OKB].
  Qed.

  Theorem inflateInit2_A : A_i2wStmt.inflateInit2_stmtA AI RESV.
  Proof.
    unfold A_i2wStmt.inflateInit2_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo pv wb HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM0 U2 U1 UF VER VSH ZSF
           PV8 PV0 SHZ PVR PVI PVS PVB FSTK FSTKS FIMG FIMGS FPV FPVS WBR.
     
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK in LOS, SZ0.
    unfold A_i2wStmt.ZSTRM_SIZE_A in *.
     
    change (fun hk : zhooks zghost => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb)
      with (fun hk : zhooks zghost => sbind (zalloc hk 1 SIZEOF_inflate_state) (fun r => A_i2ModelA.i2k wb r hk)).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZLiftSplitA.zliftD_splitA (amallocD RESV) afreeD req_fa G0
              (fun hk : zhooks zghost => zalloc hk 1 SIZEOF_inflate_state)
              (fun r (hk : zhooks zghost) => A_i2ModelA.i2k wb r hk)).
    { intros t sc cf b g E. cbn in E. destruct (aef_bit sc (sched_ext cf) t); injection E as <- <-; split; reflexivity. }
    { intros b t sc cf l a g E. cbv beta in E |- *. rewrite A_i2ModelA.i2k_runA in E |- *. injection E as <- <-. cbn.
      rewrite app_nil_r. reflexivity. }
    { intros b t sc cf l N a g _. exact (N _ _ (A_i2ModelA.i2k_runA req_fa G0 wb b t sc cf [])). }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    apply fresh_splitA in ZSF. destruct ZSF as (ZS0 & ZSW & ZS88).
    destruct VSH as (vk & VSK & VOK & VKR).
    assert (FIMG' : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)) by exact FIMG.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (FPVS' : rng RNG (shadow_of pv) 14) by (rewrite <- NZP; exact FPVS).
    unfold HIGHMEM_LO in *.
    assert (FVS : rng RNG (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) 1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMGS| |];
        unfold A_i2wStmt.A_ZLIB_VERSION_A, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
    assert (GEO : A_i2Stmt.ai2A_geo spZ lo pv).
    { unfold A_i2Stmt.ai2A_geo; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj PVR (conj PVS (conj _ _)))))))));
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia. }
    assert (FP0 : A_i2Stmt.ai2A_fp RNG spZ pv).
    { unfold A_i2Stmt.ai2A_fp; refine (conj FIMG' (conj _ (conj FPV FPVS')));
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK; lia. }
    eapply (A_i2F.ai2A_enter_ok RNG FR fc spZ lo pv _ m A_i2wStmt.A_ZLIB_VERSION_A vk 0 0 AddrAS.f_fa_zalloc_hook
              AddrAS.f_fa_zfree_hook 0 wb);
      [ exact GEO| exact FP0| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| lia| lia| lia| reflexivity| lia| lia
      | unfold A_i2wStmt.A_ZLIB_VERSION_A; lia| exact VER| exact VSK| exact VOK| exact VKR
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMG'| unfold A_i2wStmt.A_ZLIB_VERSION_A; lia
                                                                  | unfold A_i2wStmt.A_ZLIB_VERSION_A; lia]
      | exact FVS
      | ].
    intros m1 jk a4' a5' a6' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1.
    apply evtF_done.
     
    assert (HP1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 _ HP MU1 WM1 _).
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      - left; left; lia.
      - right; left. destruct PVB as (b0 & Hb0 & B1 & B2). exists (to_ablock b0).
        split; [apply in_or_app; left; apply in_map; exact Hb0|].
        destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia. }
    assert (AEF1 : aef_cells psegsAS PAEF_BLOCK PAEF_EXT m1 d).
    { eapply aef_cells_munchA; [exact AEF| exact MU1| exact WM1|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZLiftSplitA.implMDA_bindD_fwdA.
    { eapply (A_hookFS.zalloc_hookA_ok AI RESV G0 L RNG d s (map to_ablock (LB ++ LBL) ++ FK) m1);
        [ exact HP1| exact RV| exact HCI| exact MI1| exact ST1| exact LOA
        | unfold A_hookStmtS.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK; lia
        | clear - SP16; Z.div_mod_to_equations; lia| lia| exact U2| exact U1| exact RT1| exact AEF1| exact SCH| lia| exact CFG| lia| cbv [A_iinitStmt.II_STATE_SIZE SIZEOF_inflate_state]; lia
        | cbv [A_hookStmt.HOOK_HDR_A A_hookStmtS.HOOK_HDR_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX SIZEOF_inflate_state A_iinitStmt.II_STATE_SIZE];
          lia
        | exact FSTK| exact FIMG']. }
    intros o d1 st1 RNG1 ms1 HPOST.
    unfold A_hookStmtS.zalloc_hook_postA in HPOST. cbv beta iota in HPOST.
    destruct HPOST as (FPLE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4'' & a5'' & a6'' & a7' & t3' & t4' & t5' & t6' & m2 & nb & NL
                       & EMS & ED1 & HNB & HP2 & PSO & HBLK & AEF2 & MI2 & ST2 & RT2 & HPR).
    subst ms1.
     
    apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                    (fun hk : zhooks zghost => A_i2ModelA.i2k wb o hk) d1 _ _ RNG1 st1 _ _
                    (A_i2ModelA.i2k_runA req_fa G0 wb o _ _ _ []))).
    cbn [zg_log zg_tick].
     
    unfold A_i2Stmt.ai2A_frame in *.
    assert (FRM2 : rw_cells psegsAS m2 (spZ - 112)
                     [CB 8 jk; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact FRM1|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
      split; [left; lia| unfold A_hookStmtS.hook_XA, PAEF_BLOCK; lia]. }
    assert (FP1 : A_i2Stmt.ai2A_fp RNG1 spZ pv) by exact (ai2A_fp_monoA _ _ _ _ FPLE1 FP0).
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; lia).
    assert (UZA : ret_pc (wz A_i2Stmt.A_I2_RA_ZA) = wz A_i2Stmt.A_I2_RA_ZA)
      by (apply ret_pc_even; unfold A_i2Stmt.A_I2_RA_ZA; try split; vm_compute; congruence).
    rewrite UZA.
     
    assert (KEEP2 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a ->
              ~ A_i2wStmt.i2wX pv a ->
              m2 (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m2 (Mem.wa a) <> None)).
    { intros a Ha HC NX. unfold A_i2wStmt.i2wX, LibRepA.fp_strmA in NX.
      assert (O1 : outside [(spZ - 112, spZ); (pv + 48, pv + 56)] a).
      { destruct (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as [X|X]; cbn [outside fst snd]; repeat split; try exact I; lia. }
      destruct (HPR a Ha (aclient_lowerA AI _ spZ (spZ - 112) a ltac:(lia) HC) ltac:(intros X; apply NX; right; exact X))
        as [E2 W2].
      split; [rewrite E2; exact (munch_keepA _ _ _ _ MU1 Ha O1)| intros X; apply W2, WM1, X]. }
    assert (SZ02 : stk_shz0 psegsAS m2 spZ (112 + 8192)).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepLawsA.shz0_keepK; [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| exact SZ0|].
      intros a Ra. pose proof (shadow_clientA AI (map to_ablock (LB ++ LBL) ++ FK) (spZ - 112) a ltac:(lia)) as SC.
      assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      destruct (HPR (shadow_of a) ltac:(unfold SHB in SR; lia) SC ltac:(unfold A_hookStmtS.hook_XA, PAEF_BLOCK; unfold SHB in SR; lia))
        as [E2 _].
      rewrite E2. apply (munch_keepA _ _ _ _ MU1); [unfold SHB in SR; lia|].
      pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'. cbn [outside fst snd]. unfold SHB in SR.
      repeat split; try exact I; lia. }
     
    assert (ZS0_2 : rw_cells psegsAS m2 pv [CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact ZS0| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd cells_size csize]. repeat split; try exact I; lia.
      + intros x Hx. cbn [cells_size csize] in Hx. destruct PVB as (b0 & Hb0 & B1 & B2).
        split; [right; right; left; exists (to_ablock b0); split; [apply in_or_app; left; apply in_map; exact Hb0|]|].
        * destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia.
        * unfold A_hookStmtS.hook_XA, PAEF_BLOCK. lia. }
    assert (ZSW_2 : rw_cells psegsAS m2 (pv + 48) (A_iinitStmt.aii_strm 0 0 AddrAS.f_fa_zalloc_hook AddrAS.f_fa_zfree_hook 0)).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact ZSW1|].
      intros x Hx. cbn [cells_size csize A_iinitStmt.aii_strm Nat.add] in Hx. destruct PVB as (b0 & Hb0 & B1 & B2).
      split; [right; right; left; exists (to_ablock b0); split; [apply in_or_app; left; apply in_map; exact Hb0|]|].
      * destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia.
      * unfold A_hookStmtS.hook_XA, PAEF_BLOCK. lia. }
    assert (ZS88_2 : rw_cells psegsAS m2 (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact ZS88| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd cells_size csize]. repeat split; try exact I; lia.
      + intros x Hx. cbn [cells_size csize] in Hx. destruct PVB as (b0 & Hb0 & B1 & B2).
        split; [right; right; left; exists (to_ablock b0); split; [apply in_or_app; left; apply in_map; exact Hb0|]|].
        * destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia.
        * unfold A_hookStmtS.hook_XA, PAEF_BLOCK. lia. }
    destruct o as [[b gr]|].
    2: {
       
      destruct HNB as [-> ->]. cbn [A_i2ModelA.i2k_log A_i2ModelA.i2k_res app rev].
      apply (implMDA_nolog_retA RESV). cbv beta iota.
      eapply (A_i2F.ai2A_za0_ok RNG1 FR fc spZ lo pv _ m2 jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact GEO| exact FP1| exact ST2| exact MI2| exact FRM2| ].
      intros STF.
      unfold A_i2wStmt.i2w_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
      do 14 eexists. exists FR, fc, m2, [], [].
      split; [reflexivity|]. split; [exact FRM0|].
      split; [subst d1; reflexivity|].
      split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
      split; [intros b0 []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP2|]. split; [exact PSO|]. split; [exact AEF2|].
      split; [exact MI2|]. split; [exact RT2|]. split; [exact STF|].
      split; [unfold A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK; exact SZ02|].
      split; [exact KEEP2|].
      split; [cbv [zr_rc zret0 Z_MEM_ERROR]; lia|].
      split; [cbv [zr_rc zret0 Z_MEM_ERROR Z_OK]; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [| reflexivity].
      apply fresh_splitA. exact (conj ZS0_2 (conj ZSW_2 ZS88_2)). }
     
    destruct HNB as (EB & p & A & -> & ->).
    destruct (HBLK _ (or_introl eq_refl)) as (HDR & (body & BODY) & FRB & FRBS).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr] in HDR, BODY, FRB, FRBS.
    unfold req_fa in *. cbv [SIZEOF_inflate_state A_iinitStmt.II_STATE_SIZE] in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A (32 + 1 * 7176) HP2 (or_introl eq_refl))
      as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & ASH & WRA & CHK & RRG).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABK.
     
    destruct PVB as (b0 & Hb0 & PB1 & PB2).
    assert (APV : pv + 112 <= A \/ A + 7208 <= pv).
    { assert (I1 : In (to_ablock b0) ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                                       ++ map to_ablock (LB ++ LBL) ++ FK))
        by (apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hb0).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A
                     (32 + 1 * 7176) <> to_ablock b0).
      { assert (ND' : List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)
                             :: map to_ablock (LB ++ LBL) ++ FK)) by exact ND.
        apply List.NoDup_cons_iff in ND'. destruct ND' as [NI _]. intros E. apply NI. rewrite E.
        exact (in_or_app _ _ _ (or_introl (in_map _ _ _ Hb0))). }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2 (or_introl eq_refl) I1 NE)
        as DJ.
      destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in PB1, PB2. cbn in DJ, PB1, PB2. lia. }
     
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr]. unfold A_hookStmtS.HOOK_HDR_A, A_hookStmt.HOOK_HDR_A in *.
    change (Z.to_nat (1 * 7176)) with 7176%nat in BODY.
    assert (LBODY : length body = 7176%nat) by (destruct BODY as [[[W _] _] _]; exact W).
    remember (A + 32) as S eqn:ES.
    pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'.
    assert (SHS : shz0 psegsAS m2 S 7176).
    { eapply (shz0_of_ablockA m2 A (32 + 1 * 7176) S 7176 ASH); try lia; Z.div_mod_to_equations; lia. }
     
    assert (SHZ2 : shz0 psegsAS m2 pv 112).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepLawsA.shz0_keepK; [lia| exact PV8| lia| exact SHZ1|].
      intros a Ha. destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in PB1, PB2. cbn [fst snd] in PB1, PB2.
      exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 n0 a HP1
                      (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0)))
                      HP2 (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0)))) ltac:(lia))). }
     
    assert (BWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m2 (S + 8) (7176 - 8)
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG1 (S + 8) (7176 - 8)).
    { destruct RRG as (RLO & RHI & RL0 & RH0 & RLA & RHA & RRNG & RWR).
      apply (blk_winA RNG1 m2 (S + 8) (7176 - 8) RLO RHI RL0 RH0); [lia| lia| lia| lia| lia| | exact RRNG| exact RWR].
      unfold amem_rng, HIGHMEM_LO, SHB. lia. }
    destruct BWS as [AWS WSS].
    assert (STA : A_i2Stmt.ai2A_state RNG1 spZ pv S).
    { unfold A_i2Stmt.ai2A_state, amem_rng, HIGHMEM_LO, SHB. cbv [A_iinitStmt.II_STATE_SIZE SIZEOF_inflate_state].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ WSS))))))));
        try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK; first [lia|clear - ES A16; Z.div_mod_to_equations; lia]).
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FRB| lia| lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FRBS| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, shadow_of, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
    

    assert (SZH2 : stk_shz0 psegsAS m2 (spZ - 112) (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK)).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m2 (spZ - (112 + 8192)) (112 + 8192));
        [lia| lia| lia| lia| lia| exact SZ02]. }
     
    assert (BLK0 : exists RLO RHI, RLO mod 4096 = 0 /\ RHI mod 4096 = 0 /\ RLO + 64 <= snd (fst b0)
                     /\ snd (fst b0) + snd b0 + 64 <= RHI
                     /\ rng RNG1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO))
                     /\ wr_at psegsAS m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO))).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ (fst (fst b0)) (snd (fst b0)) (snd b0)
                    HP2 (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))))) as (_ & _ & _ & _ & _ & _ & _ & X).
      exact X. }
    assert (WRA0 : wr_at psegsAS m2 (snd (fst b0)) (snd b0)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ (fst (fst b0)) (snd (fst b0)) (snd b0)
                    HP2 (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))))) as (_ & _ & _ & _ & _ & X & _).
      exact X. }
    unfold ab3_addr, ab3_size in PB1, PB2.
     
    assert (NEWX : forall a, A <= a < A + 7208 ->
              ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a).
    { intros a Ha HC. destruct HC as [X|[X|[X|X]]].
      - lia.
      - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in B. lia.
      - destruct X as (bb & Hbb & R).
        assert (NE2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p)
                        A (32 + 1 * 7176) <> bb).
        { intros E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
          assert (ND' : List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)
                                   :: map to_ablock (LB ++ LBL) ++ FK)) by exact ND.
          apply List.NoDup_cons_iff in ND'. destruct ND' as [NI _]. apply NI. rewrite E. exact Hbb. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                      (or_introl eq_refl) (or_intror Hbb) NE2) as DJ.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in DJ. lia.
      - destruct X as (a' & Ha' & ->).
        assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A1 & n1 & Hin & R)]]; [lia| |].
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as B'.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in B. lia.
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (B0 & _ & B).
            cbn in B0, B. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in B0. lia. }
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Ha.
        rewrite Z.shiftr_div_pow2 in Ha by lia. Z.div_mod_to_equations. lia. }
    destruct (A_i2ModelA.ir2_okb wb) eqn:OKB.
    2: {
       
      assert (NOK : ~ A_ir2Stmt.ir2_ok wb)
        by (intros X; apply A_i2ModelA.ir2_okb_iff in X; rewrite X in OKB; discriminate OKB).
      cbn [A_i2ModelA.i2k_log A_i2ModelA.i2k_res]. rewrite OKB. cbn [app rev].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
      eapply (A_i2F.ai2A_zaS_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
                RNG1 FR fc spZ lo pv S wb _ m2 0 AddrAS.f_fa_zalloc_hook AddrAS.f_fa_zfree_hook 0 body jk
                ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [ exact GEO| exact FP1| exact STA| exact ST2| exact MI2| exact RT2| exact SZH2| exact FRM2| exact ZSW_2
        | exact SHZ2| lia| lia| reflexivity| lia| exact WBR| exact BODY| exact LBODY| exact SHS| exact AWS
        | | intros X; exfalso; exact (NOK X)].
      intros _ m3 t0x t1x t2x a3 a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 SC0 SHS3.
      cbv [A_iinitStmt.II_STATE_SIZE] in MU3, SHS3.
      apply evtF_done.
      unfold A_i2Stmt.ai2A_frame in FRM3.
       
      assert (HP3 : AHEAPa L RNG1 (psa_m st1)
                      ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                       ++ map to_ablock (LB ++ LBL) ++ FK) m3).
      { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
        repeat (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). apply Forall_nil. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0)))) as (_ & _ & BB0).
      cbn in BB0.
      tr3s ZS0_2 m3 MU3 WM3. tr3s ZS88_2 m3 MU3 WM3.
      destruct (aii_cellsA m3 (pv + 48) 0 S AddrAS.f_fa_zalloc_hook AddrAS.f_fa_zfree_hook 0 ZSW3)
        as (W48 & W56 & W64 & W72 & W80).
       
      assert (SZ3' : stk_shz0 psegsAS m3 spZ (112 + 8192)).
      { eapply (stk_shz0_patchA _ m2 m3 spZ (112 + 8192) 112
                  (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK) SZ02 MU3 SZH3);
          try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK; alia).
        intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in Hx. outK. }
      assert (SZ3 : shz0 psegsAS m3 (spZ - 8304) 8304) by exact SZ3'.
       
      rewrite ES.
      eapply (implMDA_retswapA RESV).
      { apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                        (fun hk : zhooks zghost => zfree hk b) d1 tt (mkG (d_alloc_n d1) (d_sched32 d1) (d_cfg d1) [ZF b])
                        RNG1 st1 _ _ eq_refl)).
        pose proof (A_hookFS.zfree_hookA_ok AI RESV G0) as ZFH. unfold A_hookStmtS.zfree_hookA in ZFH.
        eapply (ZFH L RNG1 d1 st1 _ m3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (spZ - 112) lo A (32 + 1 * 7176) (32 + 1 * 7176) b p []).
        - exact HP3.
        - left. reflexivity.
        - rewrite ED1. cbn [d_blocks sd_alloc_n sd_blocks app blk_lookup]. rewrite N.eqb_refl. reflexivity.
        - exact MI3.
        - exact ST3.
        - exact LOA.
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK. lia.
        - clear - SP16; Z.div_mod_to_equations; lia.
        - lia.
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw. left.
          rewrite !unsigned_lit by (try unfold A_i2Stmt.A_I2_RA_ZF; lia).
          split; [lia|].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_stop; intros (X & _); lia|].
          split; [cbn; lia|]. split; [exact (UF NOK)|].
          exact (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 FSTK).
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by (unfold A_i2Stmt.A_I2_RA_ZF; lia). unfold A_i2Stmt.A_I2_RA_ZF. lia.
        - rewrite unsigned_lit by (unfold A_i2Stmt.A_I2_RA_ZF; lia).
          unfold A_i2Stmt.A_I2_RA_ZF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC. lia.
        - exact RT3.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 FSTK)| lia| lia].
        - exact (proj1 FP1). }
      intros d' s' RNG' ms' HQ.
      unfold A_hookStmtS.zfree_hook_postA in HQ. cbv beta iota in HQ.
      destruct HQ as (FPLE2 & z0 & z1 & z2 & za0 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z3 & z4 & z5 & z6 & m5
                      & EMS5 & ED5 & HP5 & PSO5 & MI5 & ST5 & RT5 & PRES5).
      subst ms'.
      assert (URZ : ret_pc (wz A_i2Stmt.A_I2_RA_ZF) = wz A_i2Stmt.A_I2_RA_ZF)
        by (apply ret_pc_even; unfold A_i2Stmt.A_I2_RA_ZF; try split; vm_compute; congruence).
      rewrite URZ.
       
      assert (NPF : ~ In p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.hb_ids (map to_ablock (LB ++ LBL) ++ FK))).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP2) as HID.
        change (List.NoDup (p :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.hb_ids (map to_ablock (LB ++ LBL) ++ FK))) in HID.
        apply List.NoDup_cons_iff in HID. exact (proj1 HID). }
      assert (ELB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.lb_remove p
                      ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                       ++ map to_ablock (LB ++ LBL) ++ FK) = map to_ablock (LB ++ LBL) ++ FK).
      { change ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                ++ map to_ablock (LB ++ LBL) ++ FK)
          with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)
                :: (map to_ablock (LB ++ LBL) ++ FK)).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.lb_remove.
        rewrite stdpp.list_basics.list.filter_cons_False; [exact (lb_remove_noneA p _ NPF)|].
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_kind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.abkind_eqb].
        rewrite N.eqb_refl. intros []. }
      rewrite ELB in HP5, PRES5.
       
      assert (FRM5 : rw_cells psegsAS m5 (spZ - 112)
                       [CB 8 jk; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
                        C8 ra]).
      { eapply (hpres_rw_cellsA AI _ _ (fun _ => False)); [intros a Ha HC _; exact (PRES5 a Ha HC)| exact FRM3|].
        intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx. split; [left; lia| intros []]. }
      trH W48 m5 AI PRES5 b0 Hb0. trH W56 m5 AI PRES5 b0 Hb0. trH W64 m5 AI PRES5 b0 Hb0. trH W72 m5 AI PRES5 b0 Hb0.
      trH W80 m5 AI PRES5 b0 Hb0. trH ZS0_2_3 m5 AI PRES5 b0 Hb0. trH ZS88_2_3 m5 AI PRES5 b0 Hb0.
      assert (SHZ5 : shz0 psegsAS m5 pv 112).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepLawsA.shz0_keepK; [lia| exact PV8| lia| exact SHZ3|].
        intros a Ha. destruct b0 as [[p0 A0] n0]. cbn [fst snd] in PB1, PB2.
        exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 n0 a HP3
                        (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))))
                        HP5 (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))) ltac:(lia))). }
      assert (SZ5 : shz0 psegsAS m5 (spZ - 8304) 8304).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepLawsA.shz0_keepK; [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| exact SZ3|].
        intros a Ha. apply (PRES5 (shadow_of a)).
        - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
        - apply (shadow_clientA AI). lia. }
       
       
      assert (FP5 : A_i2Stmt.ai2A_fp RNG' spZ pv).
      { destruct b0 as [[p0 A0] n0]. cbn [fst snd] in PB1, PB2.
        destruct (blk_fpkA AI L RNG' (psa_m s') _ m5 p0 A0 n0 pv 14 HP5
                   (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))) ltac:(lia) ltac:(lia) ltac:(lia)) as (ZA & ZS).
        exact (ai2A_fp_fpkA L _ _ spZ pv FPLE2 ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in *; lia)
                 ZA ZS FP1). }
      eapply (A_i2F.ai2A_zf_ok RNG' FR fc spZ lo pv _ m5 S jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact GEO| exact FP5| exact ST5| exact MI5| exact FRM5| at_addr W56_5| exact SHZ5|].
      intros m6 MU6 WM6 MI6 ST6 Z56_6 SHZ6.
      assert (HP6 : AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LBL) ++ FK) m6).
      { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m5 m6 _ HP5 MU6 WM6 _).
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists (to_ablock b0).
        split; [apply in_or_app; left; apply in_map; exact Hb0| cbn; lia]. }
       
      unfold A_i2wStmt.i2w_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_le_l _ _ _ _ FPLE1 FPLE2)|].
      do 14 eexists. exists FR, fc, m6, [], [].
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [rewrite ED5; subst d1; cbn [d_blocks sd_blocks sd_alloc_n app blk_remove]; rewrite N.eqb_refl; reflexivity|].
      split; [rewrite ED5; subst d1; cbn [d_alloc_n d_blocks sd_alloc_n sd_blocks]; rewrite m32_smallA by lia; lia|].
      split; [intros b' []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP6|].
      split; [rewrite PSO5; exact PSO|].
      split.
      { rewrite ED5. eapply aef_cells_munchA; [| exact MU6| exact WM6|].
        - eapply (aef_cells_presA AI _ _ m3 m5); [| exact HCI| exact PRES5].
          eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|].
          intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK. rewrite ?Z.shiftr_div_pow2 by lia.
          asplit.
        - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      split; [exact MI6|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP6 RT)|].
      split; [exact ST6|].
      split.
      { unfold stk_shz0, A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK.
        replace (spZ - (112 + 8192)) with (spZ - 8304) by lia. replace (112 + 8192) with 8304 by lia.
        eapply (shz0_munch_amemA _ m5 m6); [exact SZ5| exact MU6| | lia| clear - SP16; Z.div_mod_to_equations; lia| lia| lia].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. unfold amem_rng, HIGHMEM_LO, SHB. lia. }
      split.
      { intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
        pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
        assert (NA : ~ (A <= a < A + 7208)) by (intros R; exact (NEWX a R HC)).
        assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
        destruct (PRES5 a Ha (aclient_lowerA AI _ spZ (spZ - 112) a ltac:(lia) HC)) as [E5 W5].
        split; [| intros X; apply WM6, W5, WM3, W2, X].
        transitivity (m5 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU6 Ha); outK|]. rewrite E5.
         
        assert (SZ0' : shz0 psegsAS m (spZ - 8304) 8304) by exact SZ0.
        destruct (Z_le_gt_dec (shadow_of (spZ - 8304)) a) as [L1|L1];
          [destruct (Z_lt_ge_dec a (shadow_of spZ)) as [L2|L2]|].
        + assert (AI0 : AddrAS.img_hi <= a < 2^64)
            by (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia; alia).
          rewrite (shz0_byteA m3 _ _ a SZ3), (shz0_byteA m _ _ a SZ0'); [reflexivity| | exact AI0| | exact AI0];
            rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by lia;
            unfold shadow_of, SHB in L1, L2 |- *;
            repeat rewrite Z.shiftr_div_pow2 in L1 by lia; repeat rewrite Z.shiftr_div_pow2 in L2 by lia;
            repeat rewrite Z.shiftr_div_pow2 by lia; alia.
        + unfold shadow_of, SHB in L1, L2. rewrite Z.shiftr_div_pow2 in L1 by lia. rewrite Z.shiftr_div_pow2 in L2 by lia.
          transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2].
        + unfold shadow_of, SHB in L1. rewrite Z.shiftr_div_pow2 in L1 by lia.
          transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2]. }
      split; [cbv [zr_rc zret0 Z_STREAM_ERROR]; lia|].
      cbn [zr_rc zr_strm zret0].
      split; [cbv [Z_STREAM_ERROR Z_OK]; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [| reflexivity].
      tr3 ZS0_2_3_5 m6 MU6 WM6. tr3 ZS88_2_3_5 m6 MU6 WM6. tr3 W48_5 m6 MU6 WM6. tr3 W64_5 m6 MU6 WM6.
      tr3 W72_5 m6 MU6 WM6. tr3 W80_5 m6 MU6 WM6.
      apply fresh_splitA. split; [exact ZS0_2_3_5_3| split; [| exact ZS88_2_3_5_3]].
      unfold A_iinitStmt.aii_strm. gl W48_5_3. gl Z56_6. gl W64_5_3. gl W72_5_3. at_addr W80_5_3. }
     
    assert (OK : A_ir2Stmt.ir2_ok wb) by (apply A_i2ModelA.ir2_okb_iff; exact OKB).
    pose proof (ir2_ok_rangesA wb OK) as (WRR & WR).
    cbn [A_i2ModelA.i2k_log A_i2ModelA.i2k_res]. rewrite OKB. cbn [app rev].
    apply (implMDA_nolog_retA RESV). cbv beta iota.
      exact (inflateInit2_A_seg2 L RNG d s LB LBL FK HA m ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo pv wb HP SCH AN0 AN1 spZ LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 vk VKR PV8 PV0 PVR PVI PVS b0 Hb0 PB1 PB2 WBR AL AH TOP47 NZP GEO jk b gr d1 st1 RNG1 FPLE1 t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' m2 p ED1 EB A HP2 PSO AEF2 MI2 ST2 RT2 FRM2 FP1 USP UZA KEEP2 SZ02 ZS0_2 ZSW_2 ZS88_2 body S ES BODY NB ABK N0 ATP A16 WRA CHK RRG APV LBODY PVR' SHS SHZ2 AWS STA SZH2 BLK0 WRA0 NEWX OKB OK WRR WR).
  Qed.
End I2wA2.
