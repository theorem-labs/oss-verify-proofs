(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_zallocA A_hclearA A_u32 A_aefXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

 
Lemma sys_cells_plan : forall segs B P m m' s t l p,
  sys_wf (with_plan s t l p) ->
  magree segs P m m' ->
  (forall a, PLAN_TAB B <= a < SYS_END B -> ~ (PLAN_TAB B <= a < PLAN_TAB B + 1536) -> ~ (B + 16 <= a < B + 64) -> P a) ->
  sys_cells segs B m s ->
  rw_cells segs m' (PLAN_TAB B) [CB 1536 (map (Z_to_bv 8) (concat t))] ->
  rw_cells segs m' (B + 16) (map (fun v => C4 (Z_to_bv 64 v)) l) ->
  rw_cells segs m' (B + 40) (map (fun v => C4 (Z_to_bv 64 v)) p) ->
  sys_cells segs B m' (with_plan s t l p).
Proof.
  intros segs B P m m' s t l p WF' HM HP SC HT HL HPp.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot segs B m s 0 WF H0)) in SC.
  destruct SC as (CA & CSZ & _ & _ & CC & CPRE & CD & CPOST & _ & CBY & (junk & CS) & _).
  apply (proj2 (sys_cells_slot segs B m' (with_plan s t l p) 0 WF' H0)).
  cbn [with_plan s_absent s_size s_len s_pos s_calls s_fds s_tab s_bytes].
  pose proof WF as WF0. destruct WF0 as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & _).
  unfold NFD in LF. change (Z.to_nat 64) with 64%nat in LF.
  unfold PLAN_TAB, SYS_END, FBYTES, SINK in *.
  refine (conj (rw_cells_magree segs P m m' _ _ HM CA _)
         (conj (rw_cells_magree segs P m m' _ _ HM CSZ _)
         (conj HL
         (conj HPp
         (conj (rw_cells_magree segs P m m' _ _ HM CC _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPRE _)
         (conj (rw_cells_magree segs P m m' _ _ HM CD _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPOST _)
         (conj HT
         (conj (rw_cells_magree segs P m m' _ _ HM CBY _)
         (conj (ex_intro _ junk (rw_cells_magree segs P m m' _ _ HM CS _)) WF'))))))))))).
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LC in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size in Ha.
    replace (length (firstn (Z.to_nat 0) (s_fds s))) with 0%nat in Ha by reflexivity. exfalso. lia.
  - intros a Ha. rewrite desc_cells_size in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size, length_skipn, LF in Ha. apply HP; lia.
  - intros a Ha. change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha.
    rewrite Nat.add_0_r, of_nat_1M in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
Qed.

 
Lemma tab_set_same : forall (tab : list (list Z)) k, (k < length tab)%nat ->
  firstn k tab ++ nth k tab [] :: skipn (S k) tab = tab.
Proof. intros tab k H. rewrite <- (skipn_nth_cons tab k [] H). apply firstn_skipn. Qed.

Lemma concat_rows_length : forall (tab : list (list Z)), Forall (fun r => length r = 256%nat) tab ->
  length (concat tab) = (256 * length tab)%nat.
Proof.
  induction tab as [| r tab IH]; intros HF; [reflexivity |].
  inversion HF as [| ? ? Hr HF']; subst. cbn [concat length]. rewrite length_app, Hr, IH by exact HF'. lia.
Qed.

Lemma map_bv_byte_l : forall (l : list byte), map (Z_to_bv 8) (map bv_unsigned l) = l.
Proof.
  induction l as [|x l IH]; cbn; [reflexivity |]. f_equal; [| exact IH].
  first [apply Z_to_bv_bv_unsigned | apply bv_eq; rewrite Z_to_bv_unsigned; apply bv_wrap_small; apply bv_unsigned_in_range].
Qed.

 
Lemma plan_row_eq : forall (tab : list (list Z)) k (ents : list byte) c,
  Forall (fun r => length r = 256%nat) tab -> (k < length tab)%nat -> (c <= 256)%nat -> length ents = c ->
  firstn (256 * k) (map (Z_to_bv 8) (concat tab)) ++ ents ++ skipn c (skipn (256 * k) (map (Z_to_bv 8) (concat tab)))
  = map (Z_to_bv 8) (concat (firstn k tab ++ upd_range (nth k tab []) 0 (firstn c (map bv_unsigned ents)) :: skipn (S k) tab)).
Proof.
  intros tab k ents c HF Hk Hc HL.
  assert (HR : length (nth k tab []) = 256%nat) by (apply (proj1 (Forall_nth _ tab)) with (i := k) (d := []) in HF; [exact HF | exact Hk]).
  rewrite <- (tab_set_same tab k Hk) at 1 2.
  assert (LP : length (concat (firstn k tab)) = (256 * k)%nat).
  { assert (HF1 : Forall (fun r => length r = 256%nat) (firstn k tab))
      by (pose proof HF as HF'; rewrite <- (firstn_skipn k tab) in HF'; apply Forall_app in HF'; exact (proj1 HF')).
    rewrite (concat_rows_length _ HF1), firstn_length_le by lia. reflexivity. }
  rewrite !concat_app. cbn [concat]. rewrite !map_app.
  rewrite firstn_app, length_map, LP, Nat.sub_diag, firstn_O, app_nil_r.
  rewrite firstn_all2 by (rewrite length_map, LP; lia).
  rewrite skipn_app, length_map, LP, Nat.sub_diag, skipn_O.
  rewrite (skipn_all2 (map (Z_to_bv 8) (concat (firstn k tab)))) by (rewrite length_map, LP; lia). cbn [app].
  rewrite skipn_app, length_map, HR. replace (c - 256)%nat with 0%nat by lia. rewrite skipn_O.
  unfold upd_range. change (Z.to_nat 0) with 0%nat. rewrite firstn_O, Nat.sub_0_r, Nat.add_0_l.
  assert (LX : length (firstn c (map bv_unsigned ents)) = c) by (rewrite firstn_length_le; rewrite ?length_map; lia).
  rewrite LX.
  rewrite (firstn_all2 (n := length (nth k tab [])) (firstn c (map bv_unsigned ents))) by (rewrite LX; lia).
  rewrite (firstn_all2 (n := c) (map bv_unsigned ents)) by (rewrite length_map; lia).
  cbn [app]. rewrite !map_app, map_bv_byte_l, map_skipn', !app_assoc. reflexivity.
Qed.

 
Lemma nat_1536_le : forall p : Z, 0 <= p <= 1536 -> (Z.to_nat p <= 1536)%nat.
Proof. intros p Hp. apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. change (Z.of_nat 1536) with 1536. lia. Qed.

Lemma nat_1536_sub : forall p q : Z, 0 <= p -> 0 <= q -> p + q <= 1536 -> (Z.to_nat q <= 1536 - Z.to_nat p)%nat.
Proof.
  intros p q Hp Hq H. apply Nat2Z.inj_le. rewrite Nat2Z.inj_sub by (apply nat_1536_le; lia).
  rewrite !Z2Nat.id by lia. change (Z.of_nat 1536) with 1536. lia.
Qed.

 
Lemma tab_set_length : forall {A : Type} (tab : list A) k r, (k < length tab)%nat ->
  length (firstn k tab ++ r :: skipn (S k) tab) = length tab.
Proof.
  intros A tab k r H. rewrite length_app. cbn [length]. rewrite firstn_length_le by lia. rewrite length_skipn. lia.
Qed.

Lemma tab_set_Forall : forall {A : Type} (P : A -> Prop) (tab : list A) k r,
  Forall P tab -> P r -> Forall P (firstn k tab ++ r :: skipn (S k) tab).
Proof.
  intros A P tab k r HF HR. pose proof HF as HF2. rewrite <- (firstn_skipn k tab) in HF2.
  apply Forall_app in HF2. destruct HF2 as [H1 H2].
  apply Forall_app. split; [exact H1 |]. constructor; [exact HR |].
  replace (skipn (S k) tab) with (skipn 1 (skipn k tab)) by (rewrite skipn_skipn; reflexivity).
  destruct (skipn k tab) as [| x l]; [constructor | cbn [skipn]; inversion H2; assumption].
Qed.

Lemma Forall_firstn_l : forall {A : Type} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. exact (proj1 H).
Qed.

Lemma bytes_range_l : forall (l : list byte), Forall (fun x => 0 <= x < 256) (map bv_unsigned l).
Proof.
  intros l. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 8) with 256 in R. exact R.
Qed.

 
Lemma mask_n_eq : forall (a : word) n, 0 <= n < 2 ^ 64 ->
  Z.land (Z.land (Z.b2z (bv_unsigned a <? 1) + -1) 18446744073709551615) n = (if bv_unsigned a =? 0 then 0 else n).
Proof.
  intros a n Hn. pose proof (bv_unsigned_in_range 64 a) as Ha. unfold bv_modulus in Ha.
  destruct (Z.eqb_spec (bv_unsigned a) 0) as [E | E].
  - rewrite E. reflexivity.
  - replace (bv_unsigned a <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    change (Z.land (Z.b2z false + -1) 18446744073709551615) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. exact Hn.
Qed.

 
Lemma sys_wf_plan : forall s t l p, sys_wf s ->
  length t = Z.to_nat NKINDS -> Forall (fun r => length r = Z.to_nat PLAN_MAX /\ Forall (fun b => 0 <= b < 256) r) t ->
  length l = 6%nat -> length p = 6%nat ->
  Forall (fun v => 0 <= v <= PLAN_MAX) l -> Forall (fun v => 0 <= v < 2 ^ 32) p ->
  sys_wf (with_plan s t l p).
Proof.
  intros s t l p WF LT FT LL LP FL FP.
  destruct WF as (LB & BB & LF & _ & _ & _ & _ & LC & SZ & _ & _ & FC & FD).
  exact (conj LB (conj BB (conj LF (conj LT (conj FT (conj LL (conj LP (conj LC (conj SZ (conj FL (conj FP (conj FC FD)))))))))))).
Qed.


 
 
Lemma plan_asan_win_sub : forall (m : word -> option byte) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P' n'.
Proof.
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) H1 H2 H3.
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in *; lia|]. split; [lia|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia| exact SW].
Qed.

 
Lemma plan_win_shad_rng_sub : forall (RNG : footprint) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H HP H1 H2 H3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *.
  eapply rng_sub; [exact H | |];
    rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div; Z.div_mod_to_equations; lia.
Qed.

 
Definition plan_n2 (a1 : word) (n : Z) : Z :=
  if (if bv_unsigned a1 =? 0 then 0 else n) >? 256 then 256 else (if bv_unsigned a1 =? 0 then 0 else n).

 
Definition plan_join (P : Prop) : Prop := P.

Definition plan_lt6_P (kind : Z) (c : bool) : Prop :=
  forall (RNG : footprint) ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : sysS) (n lo : Z) (ents : list byte),
  sys_pre psegsAUS AddrAUS.d_fabsent PLAN_DEPTH_A m s sp tp lo ->
  (0 <= n < 2 ^ 64) ->
  (bv_unsigned a1 <> 0 -> bytes_at psegsAUS m (bv_unsigned a1) ents /\
                          length ents = Z.to_nat (zmin n PLAN_MAX) /\
                          buf_apart AddrAUS.d_fabsent PLAN_DEPTH_A (bv_unsigned a1) (zmin n PLAN_MAX) sp tp) ->
  sys_icpt_preA PLAN_DEPTH_A m RNG sp lo ->
  (bv_unsigned a1 <> 0 -> buf_asanA m RNG (bv_unsigned a1) (zmin n PLAN_MAX)) ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  (plan_n2 a1 n =? 0) = c ->
  evtF psegsAUS RNG (fun ms' => exists r, sys_postA PLAN_DEPTH_A []
                (fun m' => sys_cells psegsAUS AddrAUS.d_fabsent m' (sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0)))
                ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 kind) a1 (Z_to_bv 64 n) (Z_to_bv 64 6) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_plan + 0x2c))) fc None m (seg_rom psegsAUS)).
