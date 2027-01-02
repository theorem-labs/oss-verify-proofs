(*                      (                     ): r2 port (ASan pin) of         D17b/DUA/Zc/ZcUwKitA.v (replay 0) by           's relabel_a1 + repath_a1, then one hand line (                 ):       one settings line, #[local] Set Keyed Unification, which         inherited from AsanW/AInstanceF (Global there, #[local] in its r2 edition         ). Names and statements are kept otherwise. *)
(* unit-d            (zc item 6, piece Z3: the zc UWC socket's discharge;           item 1): the kit Z3's twins of
         's A_uwhookA / A_uwGDB use where the zc call differs from the fa one:
   - aunw_keep_fpZ: malloc's unwinder premise kept across a write below the caller's frame pointer - 16 (zcalloc /
                tail-call malloc with updatewindow's sp, whose frame write lies below inflate's frame pointer);
   - zcXA_imgZ: the zc hooks' cells (   's tick, errno) lie in the image;
   - fk_sh_clientZ: the shadow of a byte of a live fake frame is a client address of the heap interface
     (aclient_addr's last case), so a hook call keeps it (hpresA), value and write permission;
   - sh_lowZ / shz_keepZ / asan_win_keep_fkZ: a range's shz and its asan_win kept when the shadow bytes are kept; for
     asan_win in a 64-aligned fake frame of a 64-multiple size, through the range's minimal 64-aligned hull (inside the
     frame, inside any hull the old window names);
   - fksrcU: an object inside a live fake frame of the list, with the shadow facts __asan_memcpy reads (the fa twin
     reads them off a heap block's AI_block).
   NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwhookA A_infwHPtop A_infwHPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD.   (* LAST *)
Local Unset Lia Cache. Local Unset Nia Cache. Local Unset Nra Cache.
#[local] Set Keyed Unification.   (*                        's AsanW/AInstanceF set it Global; its r2 edition          sets it #[local] *)
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation FKB c F n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F n).

(** malloc's unwinder premise across a write below the frame pointer - 16 (it reads [s0 - 16, top) only) *)
Lemma aunw_keep_fpZ : forall (m m' : mem) L RNG lo PC (sp s0 ra : word) tr,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo PC sp s0 ra tr ->
  (forall a, bv_unsigned s0 - 16 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
     m' (Mem.wa a) = m (Mem.wa a)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m' L RNG lo PC sp s0 ra tr.
Proof.
  intros m m' L RNG lo PC sp s0 ra tr H HM. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw in *.
  destruct H as [(H1 & UC & LEN & IN & R)|H2]; [left| right; exact H2].
  split; [exact H1|]. split; [|split; [exact LEN|split; [exact IN| exact R]]].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain_frame; [exact UC| exact HM].
Qed.

(** the zc hooks' cells lie in the image *)
Lemma zcXA_imgZ : forall a, ZcHkStmtIA.zcXA a -> 0 <= a /\ a + 1 <= AddrA.img_hi.
Proof.
  intros a H.
  assert (E1 : 0 <= PAEF_BLOCK /\ PAEF_BLOCK + 12 <= AddrA.img_hi) by (vm_compute; split; discriminate).
  assert (E2 : 0 <= RERRNO_A /\ RERRNO_A + 4 <= AddrA.img_hi) by (vm_compute; split; discriminate).
  unfold ZcHkStmtIA.zcXA in H. lia.
Qed.

(** nshz at any start (A_infwHPtop.nshz_eqI without its sign premise) *)
Lemma nshz_eqZ : forall P len, 0 < len -> Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len H1. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. Z.to_euclidean_division_equations; lia.
Qed.

(** the shadow bytes of a range of application memory below 2 ^ 47 lie in [SHB, HIGHMEM_LO) *)
Lemma sh_lowZ : forall P n a, 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  shadow_of P <= a < shadow_of P + Z.of_nat (nshz P n) -> SHB <= a < HIGHMEM_LO.
Proof.
  intros P n a HP Hn HE Ha. rewrite A_infwHPtop.nshz_eqI in Ha by lia. rewrite ShadowSym.shadow_of_div in Ha.
  change (2 ^ 3) with 8 in Ha. unfold SHB, HIGHMEM_LO. Z.to_euclidean_division_equations; lia.
Qed.

Section KitRC.
Context {rc : runConstT}.

(** the shadow of a byte of a live fake frame of the list is a client address *)
Lemma fk_sh_clientZ : forall CI (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock) sp c A k P n a,
  In (FKB c A k) LB -> A <= P -> P + n <= A + k -> 0 <= P -> 0 < n ->
  shadow_of P <= a < shadow_of P + Z.of_nat (nshz P n) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a.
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

(** the shadow of one byte of a live fake frame of the list is a client address *)
Lemma fk_sh_client1Z : forall CI (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock) sp c A k x,
  In (FKB c A k) LB -> A <= x < A + k ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp (shadow_of x).
Proof.
  intros CI LB sp c A k x Hin Hx. right; right; right. exists x. split.
  - right; right. exists c, A, k. split; [exact Hin| lia].
  - rewrite A_infwHPA.shad_shadow_ofI. reflexivity.
Qed.

(** shz kept when its shadow bytes are *)
Lemma shz_keepZ : forall (m m' : mem) P n, 0 <= P -> 0 < n ->
  shz psegs m P n ->
  (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P n) -> A_uwhookA.eqonU m m' a) ->
  shz psegs m' P n.
Proof.
  intros m m' P n HP Hn (r & LR & H) HK. exists r. split; [exact LR|]. unfold u8ro in *.
  apply (A_uwhookA.bytes_at_eqonU m m' _ _ H). intros a Ha. apply HK.
  unfold shz_bytes in Ha. rewrite length_app, repeat_length in Ha. cbn [length] in Ha.
  assert (N1 : (1 <= nshz P n)%nat).
  { pose proof (A_infwHPtop.nshz_eqI P n HP Hn) as E. Z.to_euclidean_division_equations; lia. }
  lia.
Qed.

(** asan_win kept for a range inside a 64-aligned fake frame of a 64-multiple size, when the shadow of every fake
    byte is: the range's minimal 64-aligned hull lies inside the frame and inside the old window's hull *)
Lemma asan_win_keep_fkZ : forall (m m' : mem) (CI : list (Z * Z))
    (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock) (sp : Z) c A k P n,
  In (FKB c A k) LB -> A mod 64 = 0 -> k mod 64 = 0 -> A <= P -> P + n <= A + k -> 0 < n -> 0 <= A ->
  A + k <= 2 ^ 47 ->
  Callee6a.asan_win m P n ->
  (forall x, A <= x < A + k -> A_uwhookA.eqonU m m' (shadow_of x)) ->
  Callee6a.asan_win m' P n.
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

(** an object inside a live fake frame of the list (64-aligned, of a 64-multiple size), with the shadow facts
    __asan_memcpy reads at m and the footprint of its shadow window *)
Definition fksrcU (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock) (m : mem) (RNG : footprint) (P n : Z)
  : Prop :=
  (exists c A k, In (FKB c A k) LB /\ A <= P /\ P + n <= A + k /\ A mod 64 = 0 /\ k mod 64 = 0)
  /\ shz psegs m P n /\ Callee6a.asan_win m P n /\ CalleeF6a.win_shad_rng RNG P n.
