                                                                                                                   
                                                                                                                                                                                                             
                                                                                                                   
                        
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             
                                                                                                                  
                                                                              
                                                                                                                  
                                                                                                               
                                                                         
                                                                                                       
                                                                                              
                                                                                                                     
                                                                                                                       
                                                  
                                                                                                                   
                                             
          
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwhookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHPtop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD.             
Local Unset Lia Cache. Local Unset Nia Cache. Local Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation FKB c F n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F n).

                                                                                                           
Lemma aunw_keep_fpZ : forall (m m' : mem) L RNG lo PC (sp s0 ra : word) tr,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo PC sp s0 ra tr ->
  (forall a, bv_unsigned s0 - 16 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
     m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m' L RNG lo PC sp s0 ra tr.
Proof.
  intros m m' L RNG lo PC sp s0 ra tr H HM. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw in *.
  destruct H as [(H1 & UC & LEN & IN & R)|H2]; [left| right; exact H2].
  split; [exact H1|]. split; [|split; [exact LEN|split; [exact IN| exact R]]].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uchain_frame; [exact UC| exact HM].
Qed.

                                           
Lemma zcXA_imgZ : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.zcXA a -> 0 <= a /\ a + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi.
Proof.
  intros a H.
  assert (E1 : 0 <= PAEF_BLOCK /\ PAEF_BLOCK + 12 <= AddrAU.img_hi) by (vm_compute; split; discriminate).
  assert (E2 : 0 <= RERRNO_A /\ RERRNO_A + 4 <= AddrAU.img_hi) by (vm_compute; split; discriminate).
  unfold ZcHkStmtIA.zcXA in H. lia.
Qed.

                                                                        
Lemma nshz_eqZ : forall P len, 0 < len -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len H1. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. Z.to_euclidean_division_equations; lia.
Qed.

                                                                                              
Lemma sh_lowZ : forall P n a, 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO.
Proof.
  intros P n a HP Hn HE Ha. rewrite A_infwHPtop.nshz_eqI in Ha by lia. rewrite ShadowSym.shadow_of_div in Ha.
  change (2 ^ 3) with 8 in Ha. unfold SHB, HIGHMEM_LO. Z.to_euclidean_division_equations; lia.
Qed.

Section KitRC.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

                                                                                
Lemma fk_sh_clientZ : forall CI (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) sp c A k P n a,
  In (FKB c A k) LB -> A <= P -> P + n <= A + k -> 0 <= P -> 0 < n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a.
Proof.
  intros CI LB sp c A k P n a Hin H1 H2 HP Hn Ha. right; right; right.
  rewrite A_infwHPtop.nshz_eqI in Ha by lia. rewrite ShadowSym.shadow_of_div in Ha. change (2 ^ 3) with 8 in Ha.
  destruct (Z_le_gt_dec (8 * (a - 2147450880)) P) as [Hle|Hgt].
  - exists P. split.
    + right; right. exists c, A, k. split; [exact Hin| lia].
    + rewrite A_infwHPA.shad_shadow_ofI, ShadowSym.shadow_of_div. change (2 ^ 3) with 8.
      Z.to_euclidean_division_equations; lia.
  - exists (8 * (a - 2147450880)). split.
    + right; right. exists c, A, k. split; [exact Hin|]. Z.to_euclidean_division_equations; lia.
    + rewrite A_infwHPA.shad_shadow_ofI, ShadowSym.shadow_of_div. change (2 ^ 3) with 8.
      Z.to_euclidean_division_equations; lia.
Qed.

                                                                                  
Lemma fk_sh_client1Z : forall CI (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) sp c A k x,
  In (FKB c A k) LB -> A <= x < A + k ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x).
Proof.
  intros CI LB sp c A k x Hin Hx. right; right; right. exists x. split.
  - right; right. exists c, A, k. split; [exact Hin| lia].
  - rewrite A_infwHPA.shad_shadow_ofI. reflexivity.
Qed.

                                         
Lemma shz_keepZ : forall (m m' : mem) P n, 0 <= P -> 0 < n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n ->
  (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.eqonU m m' a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P n.
Proof.
  intros m m' P n HP Hn (r & LR & H) HK. exists r. split; [exact LR|]. unfold u8ro in *.
  apply (A_uwhookA.bytes_at_eqonU m m' _ _ H). intros a Ha. apply HK.
  unfold shz_bytes in Ha. rewrite length_app, repeat_length in Ha. cbn [length] in Ha.
  assert (N1 : (1 <= nshz P n)%nat).
  { pose proof (A_infwHPtop.nshz_eqI P n HP Hn) as E. Z.to_euclidean_division_equations; lia. }
  lia.
Qed.

                                                                                                                 
                                                                                                          
Lemma asan_win_keep_fkZ : forall (m m' : mem) (CI : list (Z * Z))
    (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (sp : Z) c A k P n,
  In (FKB c A k) LB -> A mod 64 = 0 -> k mod 64 = 0 -> A <= P -> P + n <= A + k -> 0 < n -> 0 <= A ->
  A + k <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n ->
  (forall x, A <= x < A + k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.eqonU m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m' P n.
Proof.
  intros m m' CI LB sp c A k P n Hin A64 K64 H1 H2 Hn A0 AT (AMR & NL & RLO & RHI & R1 & R2 & R3 & R4 & SW) HK.
  split; [exact AMR|]. split; [exact NL|].
  set (L0 := 64 * (P / 64)). set (H0 := 64 * ((P + n + 63) / 64)).
  assert (B : RLO <= L0 /\ L0 <= P /\ P + n <= H0 /\ H0 <= RHI /\ A <= L0 /\ H0 <= A + k /\ L0 mod 64 = 0
              /\ H0 mod 64 = 0 /\ L0 < H0).
  { subst L0 H0. clear - R1 R2 R3 R4 A64 K64 H1 H2 Hn A0. Z.to_euclidean_division_equations; nia. }
  destruct B as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  exists L0, H0. split; [exact B7|]. split; [exact B8|]. split; [exact B2|]. split; [exact B3|].
  unfold shw in *. destruct SW as (S0 & S1 & SW).
  assert (NE : forall X Y, X mod 64 = 0 -> Y mod 64 = 0 -> X < Y -> Z.of_nat (nshz X (Y - X)) = (Y - X) / 8).
  { intros X Y HXm HYm HXY. rewrite nshz_eqZ by lia. Z.to_euclidean_division_equations; lia. }
  pose proof (NE RLO RHI R1 R2 ltac:(lia)) as EO. pose proof (NE L0 H0 B7 B8 B9) as EN.
  rewrite EO in S1, SW. rewrite EN. rewrite !ShadowSym.shadow_of_div in *. change (2 ^ 3) with 8 in *.
  split; [Z.to_euclidean_division_equations; lia|]. split; [Z.to_euclidean_division_equations; lia|].
  intros i Hi.
  set (x := L0 / 8 + 2147450880 + i).
  assert (XB : A <= 8 * (x - 2147450880) < A + k) by (subst x; Z.to_euclidean_division_equations; lia).
  assert (XE : shadow_of (8 * (x - 2147450880)) = x)
    by (rewrite ShadowSym.shadow_of_div; change (2 ^ 3) with 8; subst x; Z.to_euclidean_division_equations; lia).
  pose proof (HK _ XB) as HKx. rewrite XE in HKx. destruct HKx as (_ & WV). apply WV.
  pose proof (SW (x - (RLO / 8 + 2147450880)) ltac:(subst x; Z.to_euclidean_division_equations; lia)) as SWx.
  replace (RLO / 8 + 2147450880 + (x - (RLO / 8 + 2147450880))) with x in SWx by lia. exact SWx.
Qed.
End KitRC.

                                                                                                             
                                                                      
Definition fksrcU (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m : mem) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (P n : Z)
  : Prop :=
  (exists c A k, In (FKB c A k) LB /\ A <= P /\ P + n <= A + k /\ A mod 64 = 0 /\ k mod 64 = 0)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n.
