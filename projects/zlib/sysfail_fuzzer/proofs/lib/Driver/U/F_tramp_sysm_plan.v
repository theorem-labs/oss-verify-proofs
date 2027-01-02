(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import WriteKitP.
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


 
Definition plan_lt6_P (kind : Z) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : sysS) (n lo : Z) (ents : list byte),
  sys_pre psegsUS AddrUS.d_fabsent 32 m s sp tp lo ->
  (0 <= n < 2 ^ 64) ->
  (bv_unsigned a1 <> 0 -> bytes_at psegsUS m (bv_unsigned a1) ents /\
                          length ents = Z.to_nat (zmin n PLAN_MAX) /\
                          buf_apart AddrUS.d_fabsent 32 (bv_unsigned a1) (zmin n PLAN_MAX) sp tp) ->
  evt psegsUS (fun ms' => exists r, sys_post psegsUS AddrUS.d_fabsent 32 []
                (fun m' => sys_cells psegsUS AddrUS.d_fabsent m' (sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0)))
                ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 kind) a1 (Z_to_bv 64 n) (Z_to_bv 64 6) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_plan + 0x2c))) fc None m (seg_rom psegsUS)).

Lemma plan_lt6_0 : forall kind, kind = 0 -> plan_lt6_P kind.
Proof.
  intros kind EK. unfold plan_lt6_P.
  intros ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s n lo ents PRE HN EN.
  assert (K : kind < 6) by lia.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof SC as SC0.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & _ & _ & _ & _ & CT & _ & _ & _).
  destruct WF as (_ & _ & _ & _ & _ & LL & LP & _ & _ & FL & FP & _ & _).
    unfold SYS_END, PLAN_TAB in SEP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp);
                            (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))]%Z m) as MU.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU2.
    pose proof (wmono_refl psegsUS m) as WM.
    pose proof (conj CT (conj CL (conj CP I))) as KEEP. clear CT CL CP.
    carve_frame 32%nat ST.
    lstep. lstep. lstep. lstep.
     
    match type of MU2 with munch ?W2 m ?m1 =>
      destruct KEEP as (CT & CL & CP & _);
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CT) as CT1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CL) as CL1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CP) as CP1;
      assert (SC1 : sys_cells psegsUS AddrUS.d_fabsent m1 s)
        by (apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM)); [| exact SC0];
            intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia);
      assert (ENm : bv_unsigned a1 <> 0 -> bytes_at psegsUS m1 (bv_unsigned a1) ents /\
                      length ents = Z.to_nat (zmin n PLAN_MAX) /\
                      buf_apart AddrUS.d_fabsent 32 (bv_unsigned a1) (zmin n PLAN_MAX) sp tp)
        by (intros A1; destruct (EN A1) as (SRC & LEN & BA); split; [| exact (conj LEN BA)];
            assert (ZM : 0 <= zmin n PLAN_MAX) by (unfold zmin, PLAN_MAX; destruct (n <? 256); lia);
            pose proof BA as BA0; unfold buf_apart in BA0; destruct BA0 as [B0 | (_ & B1 & _)];
            [ rewrite B0 in LEN; destruct ents as [| b0 ents]; [| cbn in LEN; discriminate LEN];
              apply bytes_at_nil; pose proof (bv_unsigned_in_range 64 a1) as R; unfold bv_modulus in R;
              change (2 ^ Z.of_N 64) with (2 ^ 64) in R; lia
            | apply (bytes_at_transport psegsUS _ m m1 _ _ SRC MU2); cbn [disjoint_from]; split; [| exact I];
              rewrite LEN; lia ])
    end.
    specialize (CT1 ltac:(intros x Hx; change (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]))
                            with 1536 in Hx; unfold PLAN_TAB in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CL1 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CP1 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    clear CT CL CP EN MU2 SC0.
    match goal with |- context [MS _ _ _ _ _ ?mm _] =>
      pose proof (munch_refl [(addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent - 1054208 + 1536));
                              (addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU3;
      pose proof (wmono_refl psegsUS mm) as WM3
    end.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    rewrite (mask_n_eq a1 n HN).
    set (NN := if bv_unsigned a1 =? 0 then 0 else n).
    set (n2 := if NN >? 256 then 256 else NN).
    assert (HNN : 0 <= NN < 2 ^ 64) by (unfold NN; destruct (bv_unsigned a1 =? 0); lia).
    eassert (CONT : _); [ | if_cases K1; zify_cond K1;
      [ assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 NN)
          by (f_equal; unfold n2; replace (NN >? 256) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia);
              reflexivity); rewrite <- E0 at 1; clear E0
      | lstep; assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 256)
          by (f_equal; unfold n2; destruct (NN >? 256) eqn:E; [reflexivity | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]); rewrite <- E0 at 1; clear E0 ]; exact CONT ].
    all: assert (HN2 : 0 <= n2 <= 256) by (unfold n2; destruct (NN >? 256) eqn:E;
                                           [lia | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]).
    all: assert (MODEL : sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0) =
             with_plan s (firstn (Z.to_nat kind) (s_tab s) ++
                          (if n2 =? 0 then nth (Z.to_nat kind) (s_tab s) []
                           else upd_range (nth (Z.to_nat kind) (s_tab s) []) 0 (firstn (Z.to_nat n2) (map bv_unsigned ents)))
                          :: skipn (S (Z.to_nat kind)) (s_tab s))
                       (setz (s_len s) kind n2) (setz (s_pos s) kind 0))
           by (unfold sysm_plan, NKINDS, PLAN_MAX;
               replace (kind >=? 6) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia); reflexivity).
    all: lstep.
    all: if_cases K2; zify_cond K2.
    all: try (exfalso; clear - K1 K2; lia).
    all: pose proof (sys_cells_wf _ _ _ _ SC1) as WFs.
    all: destruct WFs as (_ & _ & _ & LT & FT & _).
    all: match type of CT1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CT1 end.
    all: pose (ko := (256 * Z.to_nat kind)%nat).
    all: assert (HK0 : (ko <= 1536)%nat) by (unfold ko; lia).
    all: assert (HK1 : (Z.to_nat n2 <= 1536 - ko)%nat) by (unfold ko; lia).
     
    2: destruct (rw_cells_CB_split2 psegsUS _ _ 1536 _ ko HK0 CT1) as [CTa CTb].
    2: destruct (rw_cells_CB_split2 psegsUS _ _ (1536 - ko) _ (Z.to_nat n2) HK1 CTb) as [CTm CTp].
    2: clear CTb.
    all: subst kind.
    all: rewrite MODEL.
    2: lstep; lstep; lstep; lstep; lstep; lstep.
     
    2: assert (A1 : bv_unsigned a1 <> 0)
            by (intro E; assert (E2 : NN = 0) by (unfold NN; rewrite E; reflexivity);
                assert (E3 : n2 = 0) by (unfold n2; rewrite E2; reflexivity); clear - K2 E2 E3; lia).
    2: destruct (ENm A1) as (SRC & LEN & BA).
    2: assert (NNn : NN = n)
            by (unfold NN; replace (bv_unsigned a1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A1); reflexivity).
    2: assert (N2z : n2 = zmin n PLAN_MAX)
            by (unfold n2, zmin, PLAN_MAX; rewrite NNn, Z.gtb_ltb; destruct (Z.ltb_spec 256 n); destruct (Z.ltb_spec n 256); lia).
    2: pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
    2: rewrite LEN, <- N2z in SB0.
    2: pose proof (bv_unsigned_in_range 64 a1) as AR.
    2: unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
    2: unfold buf_apart, PLAN_TAB, SYS_END in BA; rewrite <- N2z in BA.
    2: rewrite <- (Z_to_bv_unsigned_id a1).
    2: eapply (memcpy_ZnPS _ _ F fc) with (Sr := bv_unsigned a1) (n := n2) (src := ents);
            [ lia | lia | lia | lia | lia | exact SRC | rewrite LEN, N2z; reflexivity | exact CTm
            | destruct BA as [BA | (BA & _ & _)]; [lia | unfold ko in *; lia] | exact MI | ].
    2: intros t0' t1' t2' a1' a2' a3' a4'' a5' a6' a7' t3' t4' t5' t6' m' MUm WMm MIm DC SB; clear BA A1 ENm.
    2: fix_ret.
     
    2: pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG FR) as FR2;
          specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside];
                                split; [destruct SEP; unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CL1) as CL2;
          specialize (CL2 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CP1) as CP2;
          specialize (CP2 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTa) as CTa2;
          specialize (CTa2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTp) as CTp2;
          specialize (CTp2 ltac:(intros x Hx; destruct Hx as [Hx _]; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: assert (ST2 : stk psegsUS m' lo (bv_unsigned sp + -32))
            by (eapply stk_transport_mrd; [exact ST | exact MUm | exact WMm |];
                intros x Hx; destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko)) as [L1 | L1];
                [left; cbn [outside]; split; [unfold ko in *; lia | exact I] |];
                destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko + n2)) as [L2 | L2];
                [right; apply (rw_cells_mrd _ _ _ x DC); cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia;
                 unfold ko in *; lia |
                 left; cbn [outside]; split; [unfold ko in *; lia | exact I]]).
    2: match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MU3w : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
    2: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
    2: pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
    2: pose proof (wmono_trans psegsUS _ _ _ WM3 WMm) as WM3t.
     
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ DC CTp2) as M1.
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ CTa2 M1) as M2.
    2: replace (ko + (Z.to_nat n2 + (1536 - ko - Z.to_nat n2)))%nat with 1536%nat in M2 by (unfold ko in *; lia).
    2: unfold ko in M2.
    2: rewrite (plan_row_eq (s_tab s) _ ents (Z.to_nat n2)) in M2;
            [| eapply Forall_impl; [| exact FT]; intros r Hr; exact (proj1 Hr) | rewrite LT; unfold NKINDS; cbn; lia | lia
             | rewrite LEN, N2z; reflexivity].
    2: replace (n2 =? 0) with false by (symmetry; apply Z.eqb_neq; intro E; apply K2; unfold n2 in *; rewrite NNn in *;
                                           first [exact E | destruct (n >? 256); lia]).
    2: clear MU MU3 WM WM3 MI FR ST CL1 CP1 MUm WMm MG MUw MU3w CTa CTp CTm M1 DC CTa2 CTp2 CT1 SB SRC K2 HK0 HK1 ko.
    2: rename MUt into MU; rename MU3t into MU3; rename WMt into WM; rename WM3t into WM3; rename MIm into MI;
          rename FR2 into FR; rename ST2 into ST; rename CL2 into CL1; rename CP2 into CP1; rename M2 into CT1.
     
    1: replace (n2 =? 0) with true by (symmetry; apply Z.eqb_eq; unfold n2; rewrite K2; reflexivity).
    1: rewrite tab_set_same by (rewrite LT; unfold NKINDS; cbn; lia).
     
    all: pose proof (conj CT1 I) as CTK; clear CT1.
    all: match goal with |- context [MS _ _ _ _ _ ?mm _] =>
           pose proof (munch_refl [(addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU4;
           pose proof (wmono_refl psegsUS mm) as WM4
         end.
    all: remember (s_len s) as ll eqn:ELL; remember (s_pos s) as pl eqn:EPL.
    all: destruct ll as [|l0 [|l1 [|l2 [|l3 [|l4 [|l5 [|l6 lr]]]]]]]; cbn [length] in LL; try discriminate.
    all: destruct pl as [|p0 [|p1 [|p2 [|p3 [|p4 [|p5 [|p6 pr]]]]]]]; cbn [length] in LP; try discriminate.
    all: cbn [map] in CL1, CP1.
    all: match type of CL1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CL1 end.
    all: match type of CP1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CP1 end.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep; lstep; lstep; lstep; lstep.
    all: release_frame FR ST (bv_unsigned sp).
    all: apply evt_done; eexists; unfold sys_post.
    all: do 15 eexists; split; [reflexivity |].
    all: split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |].
    all: refine (sys_cells_plan psegsUS AddrUS.d_fabsent _ _ _ s _ _ _ _ (magree_of_munch psegsUS _ _ _ MU3 WM3) _ SC1 _ _ _).
    all: lazymatch goal with
      | |- sys_wf _ =>
          apply sys_wf_plan;
          [ exact (sys_cells_wf _ _ _ _ SC1)
          | first [exact LT | rewrite tab_set_length by (rewrite LT; unfold NKINDS; cbn; lia); exact LT]
          | first [exact FT
                  | apply tab_set_Forall; [exact FT |];
                    match goal with |- _ /\ Forall _ (upd_range (nth ?k _ _) _ _) =>
                      pose proof (proj1 (Forall_nth _ (s_tab s)) FT k [] ltac:(rewrite LT; unfold NKINDS; cbn; lia)) as RW;
                      cbv beta in RW; destruct RW as [RW1 RW2];
                      split; [rewrite length_upd_range; exact RW1 |
                              apply Forall_upd_range; [exact RW2 | apply Forall_firstn_l; apply bytes_range_l]]
                    end]
          | reflexivity | reflexivity
          | unfold setz; apply tab_set_Forall; [exact FL | unfold PLAN_MAX; lia]
          | unfold setz; apply tab_set_Forall; [exact FP | lia] ]
      | |- forall a, _ =>
          intros a Ha H1 H2; cbn [outside]; repeat split; try exact I; clear - H1 H2; unfold PLAN_TAB in *; lia
      | |- rw_cells _ _ _ [CB _ _] =>
          refine (rw_cells_magree psegsUS _ _ _ _ _ (magree_of_munch psegsUS _ _ _ MU4 WM4) (proj1 CTK) _);
          intros x Hx; match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
            change (Z.of_nat (cells_size cs)) with 1536 in Hx end;
          unfold PLAN_TAB in Hx; cbn [outside]; split; [clear - Hx; lia | exact I]
      | |- rw_cells _ _ (_ + 16) _ => exact CL1
      | |- rw_cells _ _ (_ + 40) _ => exact CP1
      end.
Qed.

Lemma plan_lt6_1 : forall kind, kind = 1 -> plan_lt6_P kind.
Proof.
  intros kind EK. unfold plan_lt6_P.
  intros ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s n lo ents PRE HN EN.
  assert (K : kind < 6) by lia.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof SC as SC0.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & _ & _ & _ & _ & CT & _ & _ & _).
  destruct WF as (_ & _ & _ & _ & _ & LL & LP & _ & _ & FL & FP & _ & _).
    unfold SYS_END, PLAN_TAB in SEP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp);
                            (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))]%Z m) as MU.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU2.
    pose proof (wmono_refl psegsUS m) as WM.
    pose proof (conj CT (conj CL (conj CP I))) as KEEP. clear CT CL CP.
    carve_frame 32%nat ST.
    lstep. lstep. lstep. lstep.
     
    match type of MU2 with munch ?W2 m ?m1 =>
      destruct KEEP as (CT & CL & CP & _);
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CT) as CT1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CL) as CL1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CP) as CP1;
      assert (SC1 : sys_cells psegsUS AddrUS.d_fabsent m1 s)
        by (apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM)); [| exact SC0];
            intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia);
      assert (ENm : bv_unsigned a1 <> 0 -> bytes_at psegsUS m1 (bv_unsigned a1) ents /\
                      length ents = Z.to_nat (zmin n PLAN_MAX) /\
                      buf_apart AddrUS.d_fabsent 32 (bv_unsigned a1) (zmin n PLAN_MAX) sp tp)
        by (intros A1; destruct (EN A1) as (SRC & LEN & BA); split; [| exact (conj LEN BA)];
            assert (ZM : 0 <= zmin n PLAN_MAX) by (unfold zmin, PLAN_MAX; destruct (n <? 256); lia);
            pose proof BA as BA0; unfold buf_apart in BA0; destruct BA0 as [B0 | (_ & B1 & _)];
            [ rewrite B0 in LEN; destruct ents as [| b0 ents]; [| cbn in LEN; discriminate LEN];
              apply bytes_at_nil; pose proof (bv_unsigned_in_range 64 a1) as R; unfold bv_modulus in R;
              change (2 ^ Z.of_N 64) with (2 ^ 64) in R; lia
            | apply (bytes_at_transport psegsUS _ m m1 _ _ SRC MU2); cbn [disjoint_from]; split; [| exact I];
              rewrite LEN; lia ])
    end.
    specialize (CT1 ltac:(intros x Hx; change (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]))
                            with 1536 in Hx; unfold PLAN_TAB in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CL1 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CP1 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    clear CT CL CP EN MU2 SC0.
    match goal with |- context [MS _ _ _ _ _ ?mm _] =>
      pose proof (munch_refl [(addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent - 1054208 + 1536));
                              (addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU3;
      pose proof (wmono_refl psegsUS mm) as WM3
    end.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    rewrite (mask_n_eq a1 n HN).
    set (NN := if bv_unsigned a1 =? 0 then 0 else n).
    set (n2 := if NN >? 256 then 256 else NN).
    assert (HNN : 0 <= NN < 2 ^ 64) by (unfold NN; destruct (bv_unsigned a1 =? 0); lia).
    eassert (CONT : _); [ | if_cases K1; zify_cond K1;
      [ assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 NN)
          by (f_equal; unfold n2; replace (NN >? 256) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia);
              reflexivity); rewrite <- E0 at 1; clear E0
      | lstep; assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 256)
          by (f_equal; unfold n2; destruct (NN >? 256) eqn:E; [reflexivity | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]); rewrite <- E0 at 1; clear E0 ]; exact CONT ].
    all: assert (HN2 : 0 <= n2 <= 256) by (unfold n2; destruct (NN >? 256) eqn:E;
                                           [lia | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]).
    all: assert (MODEL : sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0) =
             with_plan s (firstn (Z.to_nat kind) (s_tab s) ++
                          (if n2 =? 0 then nth (Z.to_nat kind) (s_tab s) []
                           else upd_range (nth (Z.to_nat kind) (s_tab s) []) 0 (firstn (Z.to_nat n2) (map bv_unsigned ents)))
                          :: skipn (S (Z.to_nat kind)) (s_tab s))
                       (setz (s_len s) kind n2) (setz (s_pos s) kind 0))
           by (unfold sysm_plan, NKINDS, PLAN_MAX;
               replace (kind >=? 6) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia); reflexivity).
    all: lstep.
    all: if_cases K2; zify_cond K2.
    all: try (exfalso; clear - K1 K2; lia).
    all: pose proof (sys_cells_wf _ _ _ _ SC1) as WFs.
    all: destruct WFs as (_ & _ & _ & LT & FT & _).
    all: match type of CT1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CT1 end.
    all: pose (ko := (256 * Z.to_nat kind)%nat).
    all: assert (HK0 : (ko <= 1536)%nat) by (unfold ko; lia).
    all: assert (HK1 : (Z.to_nat n2 <= 1536 - ko)%nat) by (unfold ko; lia).
     
    2: destruct (rw_cells_CB_split2 psegsUS _ _ 1536 _ ko HK0 CT1) as [CTa CTb].
    2: destruct (rw_cells_CB_split2 psegsUS _ _ (1536 - ko) _ (Z.to_nat n2) HK1 CTb) as [CTm CTp].
    2: clear CTb.
    all: subst kind.
    all: rewrite MODEL.
    2: lstep; lstep; lstep; lstep; lstep; lstep.
     
    2: assert (A1 : bv_unsigned a1 <> 0)
            by (intro E; assert (E2 : NN = 0) by (unfold NN; rewrite E; reflexivity);
                assert (E3 : n2 = 0) by (unfold n2; rewrite E2; reflexivity); clear - K2 E2 E3; lia).
    2: destruct (ENm A1) as (SRC & LEN & BA).
    2: assert (NNn : NN = n)
            by (unfold NN; replace (bv_unsigned a1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A1); reflexivity).
    2: assert (N2z : n2 = zmin n PLAN_MAX)
            by (unfold n2, zmin, PLAN_MAX; rewrite NNn, Z.gtb_ltb; destruct (Z.ltb_spec 256 n); destruct (Z.ltb_spec n 256); lia).
    2: pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
    2: rewrite LEN, <- N2z in SB0.
    2: pose proof (bv_unsigned_in_range 64 a1) as AR.
    2: unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
    2: unfold buf_apart, PLAN_TAB, SYS_END in BA; rewrite <- N2z in BA.
    2: rewrite <- (Z_to_bv_unsigned_id a1).
    2: eapply (memcpy_ZnPS _ _ F fc) with (Sr := bv_unsigned a1) (n := n2) (src := ents);
            [ lia | lia | lia | lia | lia | exact SRC | rewrite LEN, N2z; reflexivity | exact CTm
            | destruct BA as [BA | (BA & _ & _)]; [lia | unfold ko in *; lia] | exact MI | ].
    2: intros t0' t1' t2' a1' a2' a3' a4'' a5' a6' a7' t3' t4' t5' t6' m' MUm WMm MIm DC SB; clear BA A1 ENm.
    2: fix_ret.
     
    2: pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG FR) as FR2;
          specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside];
                                split; [destruct SEP; unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CL1) as CL2;
          specialize (CL2 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CP1) as CP2;
          specialize (CP2 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTa) as CTa2;
          specialize (CTa2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTp) as CTp2;
          specialize (CTp2 ltac:(intros x Hx; destruct Hx as [Hx _]; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: assert (ST2 : stk psegsUS m' lo (bv_unsigned sp + -32))
            by (eapply stk_transport_mrd; [exact ST | exact MUm | exact WMm |];
                intros x Hx; destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko)) as [L1 | L1];
                [left; cbn [outside]; split; [unfold ko in *; lia | exact I] |];
                destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko + n2)) as [L2 | L2];
                [right; apply (rw_cells_mrd _ _ _ x DC); cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia;
                 unfold ko in *; lia |
                 left; cbn [outside]; split; [unfold ko in *; lia | exact I]]).
    2: match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MU3w : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
    2: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
    2: pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
    2: pose proof (wmono_trans psegsUS _ _ _ WM3 WMm) as WM3t.
     
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ DC CTp2) as M1.
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ CTa2 M1) as M2.
    2: replace (ko + (Z.to_nat n2 + (1536 - ko - Z.to_nat n2)))%nat with 1536%nat in M2 by (unfold ko in *; lia).
    2: unfold ko in M2.
    2: rewrite (plan_row_eq (s_tab s) _ ents (Z.to_nat n2)) in M2;
            [| eapply Forall_impl; [| exact FT]; intros r Hr; exact (proj1 Hr) | rewrite LT; unfold NKINDS; cbn; lia | lia
             | rewrite LEN, N2z; reflexivity].
    2: replace (n2 =? 0) with false by (symmetry; apply Z.eqb_neq; intro E; apply K2; unfold n2 in *; rewrite NNn in *;
                                           first [exact E | destruct (n >? 256); lia]).
    2: clear MU MU3 WM WM3 MI FR ST CL1 CP1 MUm WMm MG MUw MU3w CTa CTp CTm M1 DC CTa2 CTp2 CT1 SB SRC K2 HK0 HK1 ko.
    2: rename MUt into MU; rename MU3t into MU3; rename WMt into WM; rename WM3t into WM3; rename MIm into MI;
          rename FR2 into FR; rename ST2 into ST; rename CL2 into CL1; rename CP2 into CP1; rename M2 into CT1.
     
    1: replace (n2 =? 0) with true by (symmetry; apply Z.eqb_eq; unfold n2; rewrite K2; reflexivity).
    1: rewrite tab_set_same by (rewrite LT; unfold NKINDS; cbn; lia).
     
    all: pose proof (conj CT1 I) as CTK; clear CT1.
    all: match goal with |- context [MS _ _ _ _ _ ?mm _] =>
           pose proof (munch_refl [(addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU4;
           pose proof (wmono_refl psegsUS mm) as WM4
         end.
    all: remember (s_len s) as ll eqn:ELL; remember (s_pos s) as pl eqn:EPL.
    all: destruct ll as [|l0 [|l1 [|l2 [|l3 [|l4 [|l5 [|l6 lr]]]]]]]; cbn [length] in LL; try discriminate.
    all: destruct pl as [|p0 [|p1 [|p2 [|p3 [|p4 [|p5 [|p6 pr]]]]]]]; cbn [length] in LP; try discriminate.
    all: cbn [map] in CL1, CP1.
    all: match type of CL1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CL1 end.
    all: match type of CP1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CP1 end.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep; lstep; lstep; lstep; lstep.
    all: release_frame FR ST (bv_unsigned sp).
    all: apply evt_done; eexists; unfold sys_post.
    all: do 15 eexists; split; [reflexivity |].
    all: split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |].
    all: refine (sys_cells_plan psegsUS AddrUS.d_fabsent _ _ _ s _ _ _ _ (magree_of_munch psegsUS _ _ _ MU3 WM3) _ SC1 _ _ _).
    all: lazymatch goal with
      | |- sys_wf _ =>
          apply sys_wf_plan;
          [ exact (sys_cells_wf _ _ _ _ SC1)
          | first [exact LT | rewrite tab_set_length by (rewrite LT; unfold NKINDS; cbn; lia); exact LT]
          | first [exact FT
                  | apply tab_set_Forall; [exact FT |];
                    match goal with |- _ /\ Forall _ (upd_range (nth ?k _ _) _ _) =>
                      pose proof (proj1 (Forall_nth _ (s_tab s)) FT k [] ltac:(rewrite LT; unfold NKINDS; cbn; lia)) as RW;
                      cbv beta in RW; destruct RW as [RW1 RW2];
                      split; [rewrite length_upd_range; exact RW1 |
                              apply Forall_upd_range; [exact RW2 | apply Forall_firstn_l; apply bytes_range_l]]
                    end]
          | reflexivity | reflexivity
          | unfold setz; apply tab_set_Forall; [exact FL | unfold PLAN_MAX; lia]
          | unfold setz; apply tab_set_Forall; [exact FP | lia] ]
      | |- forall a, _ =>
          intros a Ha H1 H2; cbn [outside]; repeat split; try exact I; clear - H1 H2; unfold PLAN_TAB in *; lia
      | |- rw_cells _ _ _ [CB _ _] =>
          refine (rw_cells_magree psegsUS _ _ _ _ _ (magree_of_munch psegsUS _ _ _ MU4 WM4) (proj1 CTK) _);
          intros x Hx; match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
            change (Z.of_nat (cells_size cs)) with 1536 in Hx end;
          unfold PLAN_TAB in Hx; cbn [outside]; split; [clear - Hx; lia | exact I]
      | |- rw_cells _ _ (_ + 16) _ => exact CL1
      | |- rw_cells _ _ (_ + 40) _ => exact CP1
      end.
Qed.

Lemma plan_lt6_2 : forall kind, kind = 2 -> plan_lt6_P kind.
Proof.
  intros kind EK. unfold plan_lt6_P.
  intros ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s n lo ents PRE HN EN.
  assert (K : kind < 6) by lia.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof SC as SC0.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & _ & _ & _ & _ & CT & _ & _ & _).
  destruct WF as (_ & _ & _ & _ & _ & LL & LP & _ & _ & FL & FP & _ & _).
    unfold SYS_END, PLAN_TAB in SEP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp);
                            (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))]%Z m) as MU.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU2.
    pose proof (wmono_refl psegsUS m) as WM.
    pose proof (conj CT (conj CL (conj CP I))) as KEEP. clear CT CL CP.
    carve_frame 32%nat ST.
    lstep. lstep. lstep. lstep.
     
    match type of MU2 with munch ?W2 m ?m1 =>
      destruct KEEP as (CT & CL & CP & _);
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CT) as CT1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CL) as CL1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CP) as CP1;
      assert (SC1 : sys_cells psegsUS AddrUS.d_fabsent m1 s)
        by (apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM)); [| exact SC0];
            intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia);
      assert (ENm : bv_unsigned a1 <> 0 -> bytes_at psegsUS m1 (bv_unsigned a1) ents /\
                      length ents = Z.to_nat (zmin n PLAN_MAX) /\
                      buf_apart AddrUS.d_fabsent 32 (bv_unsigned a1) (zmin n PLAN_MAX) sp tp)
        by (intros A1; destruct (EN A1) as (SRC & LEN & BA); split; [| exact (conj LEN BA)];
            assert (ZM : 0 <= zmin n PLAN_MAX) by (unfold zmin, PLAN_MAX; destruct (n <? 256); lia);
            pose proof BA as BA0; unfold buf_apart in BA0; destruct BA0 as [B0 | (_ & B1 & _)];
            [ rewrite B0 in LEN; destruct ents as [| b0 ents]; [| cbn in LEN; discriminate LEN];
              apply bytes_at_nil; pose proof (bv_unsigned_in_range 64 a1) as R; unfold bv_modulus in R;
              change (2 ^ Z.of_N 64) with (2 ^ 64) in R; lia
            | apply (bytes_at_transport psegsUS _ m m1 _ _ SRC MU2); cbn [disjoint_from]; split; [| exact I];
              rewrite LEN; lia ])
    end.
    specialize (CT1 ltac:(intros x Hx; change (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]))
                            with 1536 in Hx; unfold PLAN_TAB in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CL1 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CP1 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    clear CT CL CP EN MU2 SC0.
    match goal with |- context [MS _ _ _ _ _ ?mm _] =>
      pose proof (munch_refl [(addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent - 1054208 + 1536));
                              (addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU3;
      pose proof (wmono_refl psegsUS mm) as WM3
    end.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    rewrite (mask_n_eq a1 n HN).
    set (NN := if bv_unsigned a1 =? 0 then 0 else n).
    set (n2 := if NN >? 256 then 256 else NN).
    assert (HNN : 0 <= NN < 2 ^ 64) by (unfold NN; destruct (bv_unsigned a1 =? 0); lia).
    eassert (CONT : _); [ | if_cases K1; zify_cond K1;
      [ assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 NN)
          by (f_equal; unfold n2; replace (NN >? 256) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia);
              reflexivity); rewrite <- E0 at 1; clear E0
      | lstep; assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 256)
          by (f_equal; unfold n2; destruct (NN >? 256) eqn:E; [reflexivity | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]); rewrite <- E0 at 1; clear E0 ]; exact CONT ].
    all: assert (HN2 : 0 <= n2 <= 256) by (unfold n2; destruct (NN >? 256) eqn:E;
                                           [lia | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]).
    all: assert (MODEL : sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0) =
             with_plan s (firstn (Z.to_nat kind) (s_tab s) ++
                          (if n2 =? 0 then nth (Z.to_nat kind) (s_tab s) []
                           else upd_range (nth (Z.to_nat kind) (s_tab s) []) 0 (firstn (Z.to_nat n2) (map bv_unsigned ents)))
                          :: skipn (S (Z.to_nat kind)) (s_tab s))
                       (setz (s_len s) kind n2) (setz (s_pos s) kind 0))
           by (unfold sysm_plan, NKINDS, PLAN_MAX;
               replace (kind >=? 6) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia); reflexivity).
    all: lstep.
    all: if_cases K2; zify_cond K2.
    all: try (exfalso; clear - K1 K2; lia).
    all: pose proof (sys_cells_wf _ _ _ _ SC1) as WFs.
    all: destruct WFs as (_ & _ & _ & LT & FT & _).
    all: match type of CT1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CT1 end.
    all: pose (ko := (256 * Z.to_nat kind)%nat).
    all: assert (HK0 : (ko <= 1536)%nat) by (unfold ko; lia).
    all: assert (HK1 : (Z.to_nat n2 <= 1536 - ko)%nat) by (unfold ko; lia).
     
    2: destruct (rw_cells_CB_split2 psegsUS _ _ 1536 _ ko HK0 CT1) as [CTa CTb].
    2: destruct (rw_cells_CB_split2 psegsUS _ _ (1536 - ko) _ (Z.to_nat n2) HK1 CTb) as [CTm CTp].
    2: clear CTb.
    all: subst kind.
    all: rewrite MODEL.
    2: lstep; lstep; lstep; lstep; lstep; lstep.
     
    2: assert (A1 : bv_unsigned a1 <> 0)
            by (intro E; assert (E2 : NN = 0) by (unfold NN; rewrite E; reflexivity);
                assert (E3 : n2 = 0) by (unfold n2; rewrite E2; reflexivity); clear - K2 E2 E3; lia).
    2: destruct (ENm A1) as (SRC & LEN & BA).
    2: assert (NNn : NN = n)
            by (unfold NN; replace (bv_unsigned a1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A1); reflexivity).
    2: assert (N2z : n2 = zmin n PLAN_MAX)
            by (unfold n2, zmin, PLAN_MAX; rewrite NNn, Z.gtb_ltb; destruct (Z.ltb_spec 256 n); destruct (Z.ltb_spec n 256); lia).
    2: pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
    2: rewrite LEN, <- N2z in SB0.
    2: pose proof (bv_unsigned_in_range 64 a1) as AR.
    2: unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
    2: unfold buf_apart, PLAN_TAB, SYS_END in BA; rewrite <- N2z in BA.
    2: rewrite <- (Z_to_bv_unsigned_id a1).
    2: eapply (memcpy_ZnPS _ _ F fc) with (Sr := bv_unsigned a1) (n := n2) (src := ents);
            [ lia | lia | lia | lia | lia | exact SRC | rewrite LEN, N2z; reflexivity | exact CTm
            | destruct BA as [BA | (BA & _ & _)]; [lia | unfold ko in *; lia] | exact MI | ].
    2: intros t0' t1' t2' a1' a2' a3' a4'' a5' a6' a7' t3' t4' t5' t6' m' MUm WMm MIm DC SB; clear BA A1 ENm.
    2: fix_ret.
     
    2: pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG FR) as FR2;
          specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside];
                                split; [destruct SEP; unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CL1) as CL2;
          specialize (CL2 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CP1) as CP2;
          specialize (CP2 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTa) as CTa2;
          specialize (CTa2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTp) as CTp2;
          specialize (CTp2 ltac:(intros x Hx; destruct Hx as [Hx _]; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: assert (ST2 : stk psegsUS m' lo (bv_unsigned sp + -32))
            by (eapply stk_transport_mrd; [exact ST | exact MUm | exact WMm |];
                intros x Hx; destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko)) as [L1 | L1];
                [left; cbn [outside]; split; [unfold ko in *; lia | exact I] |];
                destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko + n2)) as [L2 | L2];
                [right; apply (rw_cells_mrd _ _ _ x DC); cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia;
                 unfold ko in *; lia |
                 left; cbn [outside]; split; [unfold ko in *; lia | exact I]]).
    2: match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MU3w : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
    2: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
    2: pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
    2: pose proof (wmono_trans psegsUS _ _ _ WM3 WMm) as WM3t.
     
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ DC CTp2) as M1.
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ CTa2 M1) as M2.
    2: replace (ko + (Z.to_nat n2 + (1536 - ko - Z.to_nat n2)))%nat with 1536%nat in M2 by (unfold ko in *; lia).
    2: unfold ko in M2.
    2: rewrite (plan_row_eq (s_tab s) _ ents (Z.to_nat n2)) in M2;
            [| eapply Forall_impl; [| exact FT]; intros r Hr; exact (proj1 Hr) | rewrite LT; unfold NKINDS; cbn; lia | lia
             | rewrite LEN, N2z; reflexivity].
    2: replace (n2 =? 0) with false by (symmetry; apply Z.eqb_neq; intro E; apply K2; unfold n2 in *; rewrite NNn in *;
                                           first [exact E | destruct (n >? 256); lia]).
    2: clear MU MU3 WM WM3 MI FR ST CL1 CP1 MUm WMm MG MUw MU3w CTa CTp CTm M1 DC CTa2 CTp2 CT1 SB SRC K2 HK0 HK1 ko.
    2: rename MUt into MU; rename MU3t into MU3; rename WMt into WM; rename WM3t into WM3; rename MIm into MI;
          rename FR2 into FR; rename ST2 into ST; rename CL2 into CL1; rename CP2 into CP1; rename M2 into CT1.
     
    1: replace (n2 =? 0) with true by (symmetry; apply Z.eqb_eq; unfold n2; rewrite K2; reflexivity).
    1: rewrite tab_set_same by (rewrite LT; unfold NKINDS; cbn; lia).
     
    all: pose proof (conj CT1 I) as CTK; clear CT1.
    all: match goal with |- context [MS _ _ _ _ _ ?mm _] =>
           pose proof (munch_refl [(addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU4;
           pose proof (wmono_refl psegsUS mm) as WM4
         end.
    all: remember (s_len s) as ll eqn:ELL; remember (s_pos s) as pl eqn:EPL.
    all: destruct ll as [|l0 [|l1 [|l2 [|l3 [|l4 [|l5 [|l6 lr]]]]]]]; cbn [length] in LL; try discriminate.
    all: destruct pl as [|p0 [|p1 [|p2 [|p3 [|p4 [|p5 [|p6 pr]]]]]]]; cbn [length] in LP; try discriminate.
    all: cbn [map] in CL1, CP1.
    all: match type of CL1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CL1 end.
    all: match type of CP1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CP1 end.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep; lstep; lstep; lstep; lstep.
    all: release_frame FR ST (bv_unsigned sp).
    all: apply evt_done; eexists; unfold sys_post.
    all: do 15 eexists; split; [reflexivity |].
    all: split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |].
    all: refine (sys_cells_plan psegsUS AddrUS.d_fabsent _ _ _ s _ _ _ _ (magree_of_munch psegsUS _ _ _ MU3 WM3) _ SC1 _ _ _).
    all: lazymatch goal with
      | |- sys_wf _ =>
          apply sys_wf_plan;
          [ exact (sys_cells_wf _ _ _ _ SC1)
          | first [exact LT | rewrite tab_set_length by (rewrite LT; unfold NKINDS; cbn; lia); exact LT]
          | first [exact FT
                  | apply tab_set_Forall; [exact FT |];
                    match goal with |- _ /\ Forall _ (upd_range (nth ?k _ _) _ _) =>
                      pose proof (proj1 (Forall_nth _ (s_tab s)) FT k [] ltac:(rewrite LT; unfold NKINDS; cbn; lia)) as RW;
                      cbv beta in RW; destruct RW as [RW1 RW2];
                      split; [rewrite length_upd_range; exact RW1 |
                              apply Forall_upd_range; [exact RW2 | apply Forall_firstn_l; apply bytes_range_l]]
                    end]
          | reflexivity | reflexivity
          | unfold setz; apply tab_set_Forall; [exact FL | unfold PLAN_MAX; lia]
          | unfold setz; apply tab_set_Forall; [exact FP | lia] ]
      | |- forall a, _ =>
          intros a Ha H1 H2; cbn [outside]; repeat split; try exact I; clear - H1 H2; unfold PLAN_TAB in *; lia
      | |- rw_cells _ _ _ [CB _ _] =>
          refine (rw_cells_magree psegsUS _ _ _ _ _ (magree_of_munch psegsUS _ _ _ MU4 WM4) (proj1 CTK) _);
          intros x Hx; match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
            change (Z.of_nat (cells_size cs)) with 1536 in Hx end;
          unfold PLAN_TAB in Hx; cbn [outside]; split; [clear - Hx; lia | exact I]
      | |- rw_cells _ _ (_ + 16) _ => exact CL1
      | |- rw_cells _ _ (_ + 40) _ => exact CP1
      end.
Qed.

Lemma plan_lt6_3 : forall kind, kind = 3 -> plan_lt6_P kind.
Proof.
  intros kind EK. unfold plan_lt6_P.
  intros ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s n lo ents PRE HN EN.
  assert (K : kind < 6) by lia.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof SC as SC0.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & _ & _ & _ & _ & CT & _ & _ & _).
  destruct WF as (_ & _ & _ & _ & _ & LL & LP & _ & _ & FL & FP & _ & _).
    unfold SYS_END, PLAN_TAB in SEP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp);
                            (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))]%Z m) as MU.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU2.
    pose proof (wmono_refl psegsUS m) as WM.
    pose proof (conj CT (conj CL (conj CP I))) as KEEP. clear CT CL CP.
    carve_frame 32%nat ST.
    lstep. lstep. lstep. lstep.
     
    match type of MU2 with munch ?W2 m ?m1 =>
      destruct KEEP as (CT & CL & CP & _);
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CT) as CT1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CL) as CL1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CP) as CP1;
      assert (SC1 : sys_cells psegsUS AddrUS.d_fabsent m1 s)
        by (apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM)); [| exact SC0];
            intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia);
      assert (ENm : bv_unsigned a1 <> 0 -> bytes_at psegsUS m1 (bv_unsigned a1) ents /\
                      length ents = Z.to_nat (zmin n PLAN_MAX) /\
                      buf_apart AddrUS.d_fabsent 32 (bv_unsigned a1) (zmin n PLAN_MAX) sp tp)
        by (intros A1; destruct (EN A1) as (SRC & LEN & BA); split; [| exact (conj LEN BA)];
            assert (ZM : 0 <= zmin n PLAN_MAX) by (unfold zmin, PLAN_MAX; destruct (n <? 256); lia);
            pose proof BA as BA0; unfold buf_apart in BA0; destruct BA0 as [B0 | (_ & B1 & _)];
            [ rewrite B0 in LEN; destruct ents as [| b0 ents]; [| cbn in LEN; discriminate LEN];
              apply bytes_at_nil; pose proof (bv_unsigned_in_range 64 a1) as R; unfold bv_modulus in R;
              change (2 ^ Z.of_N 64) with (2 ^ 64) in R; lia
            | apply (bytes_at_transport psegsUS _ m m1 _ _ SRC MU2); cbn [disjoint_from]; split; [| exact I];
              rewrite LEN; lia ])
    end.
    specialize (CT1 ltac:(intros x Hx; change (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]))
                            with 1536 in Hx; unfold PLAN_TAB in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CL1 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CP1 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    clear CT CL CP EN MU2 SC0.
    match goal with |- context [MS _ _ _ _ _ ?mm _] =>
      pose proof (munch_refl [(addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent - 1054208 + 1536));
                              (addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU3;
      pose proof (wmono_refl psegsUS mm) as WM3
    end.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    rewrite (mask_n_eq a1 n HN).
    set (NN := if bv_unsigned a1 =? 0 then 0 else n).
    set (n2 := if NN >? 256 then 256 else NN).
    assert (HNN : 0 <= NN < 2 ^ 64) by (unfold NN; destruct (bv_unsigned a1 =? 0); lia).
    eassert (CONT : _); [ | if_cases K1; zify_cond K1;
      [ assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 NN)
          by (f_equal; unfold n2; replace (NN >? 256) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia);
              reflexivity); rewrite <- E0 at 1; clear E0
      | lstep; assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 256)
          by (f_equal; unfold n2; destruct (NN >? 256) eqn:E; [reflexivity | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]); rewrite <- E0 at 1; clear E0 ]; exact CONT ].
    all: assert (HN2 : 0 <= n2 <= 256) by (unfold n2; destruct (NN >? 256) eqn:E;
                                           [lia | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]).
    all: assert (MODEL : sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0) =
             with_plan s (firstn (Z.to_nat kind) (s_tab s) ++
                          (if n2 =? 0 then nth (Z.to_nat kind) (s_tab s) []
                           else upd_range (nth (Z.to_nat kind) (s_tab s) []) 0 (firstn (Z.to_nat n2) (map bv_unsigned ents)))
                          :: skipn (S (Z.to_nat kind)) (s_tab s))
                       (setz (s_len s) kind n2) (setz (s_pos s) kind 0))
           by (unfold sysm_plan, NKINDS, PLAN_MAX;
               replace (kind >=? 6) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia); reflexivity).
    all: lstep.
    all: if_cases K2; zify_cond K2.
    all: try (exfalso; clear - K1 K2; lia).
    all: pose proof (sys_cells_wf _ _ _ _ SC1) as WFs.
    all: destruct WFs as (_ & _ & _ & LT & FT & _).
    all: match type of CT1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CT1 end.
    all: pose (ko := (256 * Z.to_nat kind)%nat).
    all: assert (HK0 : (ko <= 1536)%nat) by (unfold ko; lia).
    all: assert (HK1 : (Z.to_nat n2 <= 1536 - ko)%nat) by (unfold ko; lia).
     
    2: destruct (rw_cells_CB_split2 psegsUS _ _ 1536 _ ko HK0 CT1) as [CTa CTb].
    2: destruct (rw_cells_CB_split2 psegsUS _ _ (1536 - ko) _ (Z.to_nat n2) HK1 CTb) as [CTm CTp].
    2: clear CTb.
    all: subst kind.
    all: rewrite MODEL.
    2: lstep; lstep; lstep; lstep; lstep; lstep.
     
    2: assert (A1 : bv_unsigned a1 <> 0)
            by (intro E; assert (E2 : NN = 0) by (unfold NN; rewrite E; reflexivity);
                assert (E3 : n2 = 0) by (unfold n2; rewrite E2; reflexivity); clear - K2 E2 E3; lia).
    2: destruct (ENm A1) as (SRC & LEN & BA).
    2: assert (NNn : NN = n)
            by (unfold NN; replace (bv_unsigned a1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A1); reflexivity).
    2: assert (N2z : n2 = zmin n PLAN_MAX)
            by (unfold n2, zmin, PLAN_MAX; rewrite NNn, Z.gtb_ltb; destruct (Z.ltb_spec 256 n); destruct (Z.ltb_spec n 256); lia).
    2: pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
    2: rewrite LEN, <- N2z in SB0.
    2: pose proof (bv_unsigned_in_range 64 a1) as AR.
    2: unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
    2: unfold buf_apart, PLAN_TAB, SYS_END in BA; rewrite <- N2z in BA.
    2: rewrite <- (Z_to_bv_unsigned_id a1).
    2: eapply (memcpy_ZnPS _ _ F fc) with (Sr := bv_unsigned a1) (n := n2) (src := ents);
            [ lia | lia | lia | lia | lia | exact SRC | rewrite LEN, N2z; reflexivity | exact CTm
            | destruct BA as [BA | (BA & _ & _)]; [lia | unfold ko in *; lia] | exact MI | ].
    2: intros t0' t1' t2' a1' a2' a3' a4'' a5' a6' a7' t3' t4' t5' t6' m' MUm WMm MIm DC SB; clear BA A1 ENm.
    2: fix_ret.
     
    2: pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG FR) as FR2;
          specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside];
                                split; [destruct SEP; unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CL1) as CL2;
          specialize (CL2 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CP1) as CP2;
          specialize (CP2 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTa) as CTa2;
          specialize (CTa2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTp) as CTp2;
          specialize (CTp2 ltac:(intros x Hx; destruct Hx as [Hx _]; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: assert (ST2 : stk psegsUS m' lo (bv_unsigned sp + -32))
            by (eapply stk_transport_mrd; [exact ST | exact MUm | exact WMm |];
                intros x Hx; destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko)) as [L1 | L1];
                [left; cbn [outside]; split; [unfold ko in *; lia | exact I] |];
                destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko + n2)) as [L2 | L2];
                [right; apply (rw_cells_mrd _ _ _ x DC); cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia;
                 unfold ko in *; lia |
                 left; cbn [outside]; split; [unfold ko in *; lia | exact I]]).
    2: match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MU3w : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
    2: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
    2: pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
    2: pose proof (wmono_trans psegsUS _ _ _ WM3 WMm) as WM3t.
     
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ DC CTp2) as M1.
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ CTa2 M1) as M2.
    2: replace (ko + (Z.to_nat n2 + (1536 - ko - Z.to_nat n2)))%nat with 1536%nat in M2 by (unfold ko in *; lia).
    2: unfold ko in M2.
    2: rewrite (plan_row_eq (s_tab s) _ ents (Z.to_nat n2)) in M2;
            [| eapply Forall_impl; [| exact FT]; intros r Hr; exact (proj1 Hr) | rewrite LT; unfold NKINDS; cbn; lia | lia
             | rewrite LEN, N2z; reflexivity].
    2: replace (n2 =? 0) with false by (symmetry; apply Z.eqb_neq; intro E; apply K2; unfold n2 in *; rewrite NNn in *;
                                           first [exact E | destruct (n >? 256); lia]).
    2: clear MU MU3 WM WM3 MI FR ST CL1 CP1 MUm WMm MG MUw MU3w CTa CTp CTm M1 DC CTa2 CTp2 CT1 SB SRC K2 HK0 HK1 ko.
    2: rename MUt into MU; rename MU3t into MU3; rename WMt into WM; rename WM3t into WM3; rename MIm into MI;
          rename FR2 into FR; rename ST2 into ST; rename CL2 into CL1; rename CP2 into CP1; rename M2 into CT1.
     
    1: replace (n2 =? 0) with true by (symmetry; apply Z.eqb_eq; unfold n2; rewrite K2; reflexivity).
    1: rewrite tab_set_same by (rewrite LT; unfold NKINDS; cbn; lia).
     
    all: pose proof (conj CT1 I) as CTK; clear CT1.
    all: match goal with |- context [MS _ _ _ _ _ ?mm _] =>
           pose proof (munch_refl [(addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU4;
           pose proof (wmono_refl psegsUS mm) as WM4
         end.
    all: remember (s_len s) as ll eqn:ELL; remember (s_pos s) as pl eqn:EPL.
    all: destruct ll as [|l0 [|l1 [|l2 [|l3 [|l4 [|l5 [|l6 lr]]]]]]]; cbn [length] in LL; try discriminate.
    all: destruct pl as [|p0 [|p1 [|p2 [|p3 [|p4 [|p5 [|p6 pr]]]]]]]; cbn [length] in LP; try discriminate.
    all: cbn [map] in CL1, CP1.
    all: match type of CL1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CL1 end.
    all: match type of CP1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CP1 end.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep; lstep; lstep; lstep; lstep.
    all: release_frame FR ST (bv_unsigned sp).
    all: apply evt_done; eexists; unfold sys_post.
    all: do 15 eexists; split; [reflexivity |].
    all: split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |].
    all: refine (sys_cells_plan psegsUS AddrUS.d_fabsent _ _ _ s _ _ _ _ (magree_of_munch psegsUS _ _ _ MU3 WM3) _ SC1 _ _ _).
    all: lazymatch goal with
      | |- sys_wf _ =>
          apply sys_wf_plan;
          [ exact (sys_cells_wf _ _ _ _ SC1)
          | first [exact LT | rewrite tab_set_length by (rewrite LT; unfold NKINDS; cbn; lia); exact LT]
          | first [exact FT
                  | apply tab_set_Forall; [exact FT |];
                    match goal with |- _ /\ Forall _ (upd_range (nth ?k _ _) _ _) =>
                      pose proof (proj1 (Forall_nth _ (s_tab s)) FT k [] ltac:(rewrite LT; unfold NKINDS; cbn; lia)) as RW;
                      cbv beta in RW; destruct RW as [RW1 RW2];
                      split; [rewrite length_upd_range; exact RW1 |
                              apply Forall_upd_range; [exact RW2 | apply Forall_firstn_l; apply bytes_range_l]]
                    end]
          | reflexivity | reflexivity
          | unfold setz; apply tab_set_Forall; [exact FL | unfold PLAN_MAX; lia]
          | unfold setz; apply tab_set_Forall; [exact FP | lia] ]
      | |- forall a, _ =>
          intros a Ha H1 H2; cbn [outside]; repeat split; try exact I; clear - H1 H2; unfold PLAN_TAB in *; lia
      | |- rw_cells _ _ _ [CB _ _] =>
          refine (rw_cells_magree psegsUS _ _ _ _ _ (magree_of_munch psegsUS _ _ _ MU4 WM4) (proj1 CTK) _);
          intros x Hx; match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
            change (Z.of_nat (cells_size cs)) with 1536 in Hx end;
          unfold PLAN_TAB in Hx; cbn [outside]; split; [clear - Hx; lia | exact I]
      | |- rw_cells _ _ (_ + 16) _ => exact CL1
      | |- rw_cells _ _ (_ + 40) _ => exact CP1
      end.
Qed.

Lemma plan_lt6_4 : forall kind, kind = 4 -> plan_lt6_P kind.
Proof.
  intros kind EK. unfold plan_lt6_P.
  intros ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s n lo ents PRE HN EN.
  assert (K : kind < 6) by lia.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof SC as SC0.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & _ & _ & _ & _ & CT & _ & _ & _).
  destruct WF as (_ & _ & _ & _ & _ & LL & LP & _ & _ & FL & FP & _ & _).
    unfold SYS_END, PLAN_TAB in SEP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp);
                            (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))]%Z m) as MU.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU2.
    pose proof (wmono_refl psegsUS m) as WM.
    pose proof (conj CT (conj CL (conj CP I))) as KEEP. clear CT CL CP.
    carve_frame 32%nat ST.
    lstep. lstep. lstep. lstep.
     
    match type of MU2 with munch ?W2 m ?m1 =>
      destruct KEEP as (CT & CL & CP & _);
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CT) as CT1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CL) as CL1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CP) as CP1;
      assert (SC1 : sys_cells psegsUS AddrUS.d_fabsent m1 s)
        by (apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM)); [| exact SC0];
            intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia);
      assert (ENm : bv_unsigned a1 <> 0 -> bytes_at psegsUS m1 (bv_unsigned a1) ents /\
                      length ents = Z.to_nat (zmin n PLAN_MAX) /\
                      buf_apart AddrUS.d_fabsent 32 (bv_unsigned a1) (zmin n PLAN_MAX) sp tp)
        by (intros A1; destruct (EN A1) as (SRC & LEN & BA); split; [| exact (conj LEN BA)];
            assert (ZM : 0 <= zmin n PLAN_MAX) by (unfold zmin, PLAN_MAX; destruct (n <? 256); lia);
            pose proof BA as BA0; unfold buf_apart in BA0; destruct BA0 as [B0 | (_ & B1 & _)];
            [ rewrite B0 in LEN; destruct ents as [| b0 ents]; [| cbn in LEN; discriminate LEN];
              apply bytes_at_nil; pose proof (bv_unsigned_in_range 64 a1) as R; unfold bv_modulus in R;
              change (2 ^ Z.of_N 64) with (2 ^ 64) in R; lia
            | apply (bytes_at_transport psegsUS _ m m1 _ _ SRC MU2); cbn [disjoint_from]; split; [| exact I];
              rewrite LEN; lia ])
    end.
    specialize (CT1 ltac:(intros x Hx; change (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]))
                            with 1536 in Hx; unfold PLAN_TAB in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CL1 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CP1 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    clear CT CL CP EN MU2 SC0.
    match goal with |- context [MS _ _ _ _ _ ?mm _] =>
      pose proof (munch_refl [(addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent - 1054208 + 1536));
                              (addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU3;
      pose proof (wmono_refl psegsUS mm) as WM3
    end.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    rewrite (mask_n_eq a1 n HN).
    set (NN := if bv_unsigned a1 =? 0 then 0 else n).
    set (n2 := if NN >? 256 then 256 else NN).
    assert (HNN : 0 <= NN < 2 ^ 64) by (unfold NN; destruct (bv_unsigned a1 =? 0); lia).
    eassert (CONT : _); [ | if_cases K1; zify_cond K1;
      [ assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 NN)
          by (f_equal; unfold n2; replace (NN >? 256) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia);
              reflexivity); rewrite <- E0 at 1; clear E0
      | lstep; assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 256)
          by (f_equal; unfold n2; destruct (NN >? 256) eqn:E; [reflexivity | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]); rewrite <- E0 at 1; clear E0 ]; exact CONT ].
    all: assert (HN2 : 0 <= n2 <= 256) by (unfold n2; destruct (NN >? 256) eqn:E;
                                           [lia | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]).
    all: assert (MODEL : sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0) =
             with_plan s (firstn (Z.to_nat kind) (s_tab s) ++
                          (if n2 =? 0 then nth (Z.to_nat kind) (s_tab s) []
                           else upd_range (nth (Z.to_nat kind) (s_tab s) []) 0 (firstn (Z.to_nat n2) (map bv_unsigned ents)))
                          :: skipn (S (Z.to_nat kind)) (s_tab s))
                       (setz (s_len s) kind n2) (setz (s_pos s) kind 0))
           by (unfold sysm_plan, NKINDS, PLAN_MAX;
               replace (kind >=? 6) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia); reflexivity).
    all: lstep.
    all: if_cases K2; zify_cond K2.
    all: try (exfalso; clear - K1 K2; lia).
    all: pose proof (sys_cells_wf _ _ _ _ SC1) as WFs.
    all: destruct WFs as (_ & _ & _ & LT & FT & _).
    all: match type of CT1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CT1 end.
    all: pose (ko := (256 * Z.to_nat kind)%nat).
    all: assert (HK0 : (ko <= 1536)%nat) by (unfold ko; lia).
    all: assert (HK1 : (Z.to_nat n2 <= 1536 - ko)%nat) by (unfold ko; lia).
     
    2: destruct (rw_cells_CB_split2 psegsUS _ _ 1536 _ ko HK0 CT1) as [CTa CTb].
    2: destruct (rw_cells_CB_split2 psegsUS _ _ (1536 - ko) _ (Z.to_nat n2) HK1 CTb) as [CTm CTp].
    2: clear CTb.
    all: subst kind.
    all: rewrite MODEL.
    2: lstep; lstep; lstep; lstep; lstep; lstep.
     
    2: assert (A1 : bv_unsigned a1 <> 0)
            by (intro E; assert (E2 : NN = 0) by (unfold NN; rewrite E; reflexivity);
                assert (E3 : n2 = 0) by (unfold n2; rewrite E2; reflexivity); clear - K2 E2 E3; lia).
    2: destruct (ENm A1) as (SRC & LEN & BA).
    2: assert (NNn : NN = n)
            by (unfold NN; replace (bv_unsigned a1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A1); reflexivity).
    2: assert (N2z : n2 = zmin n PLAN_MAX)
            by (unfold n2, zmin, PLAN_MAX; rewrite NNn, Z.gtb_ltb; destruct (Z.ltb_spec 256 n); destruct (Z.ltb_spec n 256); lia).
    2: pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
    2: rewrite LEN, <- N2z in SB0.
    2: pose proof (bv_unsigned_in_range 64 a1) as AR.
    2: unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
    2: unfold buf_apart, PLAN_TAB, SYS_END in BA; rewrite <- N2z in BA.
    2: rewrite <- (Z_to_bv_unsigned_id a1).
    2: eapply (memcpy_ZnPS _ _ F fc) with (Sr := bv_unsigned a1) (n := n2) (src := ents);
            [ lia | lia | lia | lia | lia | exact SRC | rewrite LEN, N2z; reflexivity | exact CTm
            | destruct BA as [BA | (BA & _ & _)]; [lia | unfold ko in *; lia] | exact MI | ].
    2: intros t0' t1' t2' a1' a2' a3' a4'' a5' a6' a7' t3' t4' t5' t6' m' MUm WMm MIm DC SB; clear BA A1 ENm.
    2: fix_ret.
     
    2: pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG FR) as FR2;
          specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside];
                                split; [destruct SEP; unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CL1) as CL2;
          specialize (CL2 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CP1) as CP2;
          specialize (CP2 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTa) as CTa2;
          specialize (CTa2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTp) as CTp2;
          specialize (CTp2 ltac:(intros x Hx; destruct Hx as [Hx _]; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: assert (ST2 : stk psegsUS m' lo (bv_unsigned sp + -32))
            by (eapply stk_transport_mrd; [exact ST | exact MUm | exact WMm |];
                intros x Hx; destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko)) as [L1 | L1];
                [left; cbn [outside]; split; [unfold ko in *; lia | exact I] |];
                destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko + n2)) as [L2 | L2];
                [right; apply (rw_cells_mrd _ _ _ x DC); cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia;
                 unfold ko in *; lia |
                 left; cbn [outside]; split; [unfold ko in *; lia | exact I]]).
    2: match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MU3w : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
    2: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
    2: pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
    2: pose proof (wmono_trans psegsUS _ _ _ WM3 WMm) as WM3t.
     
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ DC CTp2) as M1.
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ CTa2 M1) as M2.
    2: replace (ko + (Z.to_nat n2 + (1536 - ko - Z.to_nat n2)))%nat with 1536%nat in M2 by (unfold ko in *; lia).
    2: unfold ko in M2.
    2: rewrite (plan_row_eq (s_tab s) _ ents (Z.to_nat n2)) in M2;
            [| eapply Forall_impl; [| exact FT]; intros r Hr; exact (proj1 Hr) | rewrite LT; unfold NKINDS; cbn; lia | lia
             | rewrite LEN, N2z; reflexivity].
    2: replace (n2 =? 0) with false by (symmetry; apply Z.eqb_neq; intro E; apply K2; unfold n2 in *; rewrite NNn in *;
                                           first [exact E | destruct (n >? 256); lia]).
    2: clear MU MU3 WM WM3 MI FR ST CL1 CP1 MUm WMm MG MUw MU3w CTa CTp CTm M1 DC CTa2 CTp2 CT1 SB SRC K2 HK0 HK1 ko.
    2: rename MUt into MU; rename MU3t into MU3; rename WMt into WM; rename WM3t into WM3; rename MIm into MI;
          rename FR2 into FR; rename ST2 into ST; rename CL2 into CL1; rename CP2 into CP1; rename M2 into CT1.
     
    1: replace (n2 =? 0) with true by (symmetry; apply Z.eqb_eq; unfold n2; rewrite K2; reflexivity).
    1: rewrite tab_set_same by (rewrite LT; unfold NKINDS; cbn; lia).
     
    all: pose proof (conj CT1 I) as CTK; clear CT1.
    all: match goal with |- context [MS _ _ _ _ _ ?mm _] =>
           pose proof (munch_refl [(addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU4;
           pose proof (wmono_refl psegsUS mm) as WM4
         end.
    all: remember (s_len s) as ll eqn:ELL; remember (s_pos s) as pl eqn:EPL.
    all: destruct ll as [|l0 [|l1 [|l2 [|l3 [|l4 [|l5 [|l6 lr]]]]]]]; cbn [length] in LL; try discriminate.
    all: destruct pl as [|p0 [|p1 [|p2 [|p3 [|p4 [|p5 [|p6 pr]]]]]]]; cbn [length] in LP; try discriminate.
    all: cbn [map] in CL1, CP1.
    all: match type of CL1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CL1 end.
    all: match type of CP1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CP1 end.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep; lstep; lstep; lstep; lstep.
    all: release_frame FR ST (bv_unsigned sp).
    all: apply evt_done; eexists; unfold sys_post.
    all: do 15 eexists; split; [reflexivity |].
    all: split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |].
    all: refine (sys_cells_plan psegsUS AddrUS.d_fabsent _ _ _ s _ _ _ _ (magree_of_munch psegsUS _ _ _ MU3 WM3) _ SC1 _ _ _).
    all: lazymatch goal with
      | |- sys_wf _ =>
          apply sys_wf_plan;
          [ exact (sys_cells_wf _ _ _ _ SC1)
          | first [exact LT | rewrite tab_set_length by (rewrite LT; unfold NKINDS; cbn; lia); exact LT]
          | first [exact FT
                  | apply tab_set_Forall; [exact FT |];
                    match goal with |- _ /\ Forall _ (upd_range (nth ?k _ _) _ _) =>
                      pose proof (proj1 (Forall_nth _ (s_tab s)) FT k [] ltac:(rewrite LT; unfold NKINDS; cbn; lia)) as RW;
                      cbv beta in RW; destruct RW as [RW1 RW2];
                      split; [rewrite length_upd_range; exact RW1 |
                              apply Forall_upd_range; [exact RW2 | apply Forall_firstn_l; apply bytes_range_l]]
                    end]
          | reflexivity | reflexivity
          | unfold setz; apply tab_set_Forall; [exact FL | unfold PLAN_MAX; lia]
          | unfold setz; apply tab_set_Forall; [exact FP | lia] ]
      | |- forall a, _ =>
          intros a Ha H1 H2; cbn [outside]; repeat split; try exact I; clear - H1 H2; unfold PLAN_TAB in *; lia
      | |- rw_cells _ _ _ [CB _ _] =>
          refine (rw_cells_magree psegsUS _ _ _ _ _ (magree_of_munch psegsUS _ _ _ MU4 WM4) (proj1 CTK) _);
          intros x Hx; match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
            change (Z.of_nat (cells_size cs)) with 1536 in Hx end;
          unfold PLAN_TAB in Hx; cbn [outside]; split; [clear - Hx; lia | exact I]
      | |- rw_cells _ _ (_ + 16) _ => exact CL1
      | |- rw_cells _ _ (_ + 40) _ => exact CP1
      end.
Qed.

Lemma plan_lt6_5 : forall kind, kind = 5 -> plan_lt6_P kind.
Proof.
  intros kind EK. unfold plan_lt6_P.
  intros ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s n lo ents PRE HN EN.
  assert (K : kind < 6) by lia.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof SC as SC0.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & _ & _ & _ & _ & CT & _ & _ & _).
  destruct WF as (_ & _ & _ & _ & _ & LL & LP & _ & _ & FL & FP & _ & _).
    unfold SYS_END, PLAN_TAB in SEP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp);
                            (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))]%Z m) as MU.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU2.
    pose proof (wmono_refl psegsUS m) as WM.
    pose proof (conj CT (conj CL (conj CP I))) as KEEP. clear CT CL CP.
    carve_frame 32%nat ST.
    lstep. lstep. lstep. lstep.
     
    match type of MU2 with munch ?W2 m ?m1 =>
      destruct KEEP as (CT & CL & CP & _);
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CT) as CT1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CL) as CL1;
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM) CP) as CP1;
      assert (SC1 : sys_cells psegsUS AddrUS.d_fabsent m1 s)
        by (apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS W2 m m1 MU2 WM)); [| exact SC0];
            intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia);
      assert (ENm : bv_unsigned a1 <> 0 -> bytes_at psegsUS m1 (bv_unsigned a1) ents /\
                      length ents = Z.to_nat (zmin n PLAN_MAX) /\
                      buf_apart AddrUS.d_fabsent 32 (bv_unsigned a1) (zmin n PLAN_MAX) sp tp)
        by (intros A1; destruct (EN A1) as (SRC & LEN & BA); split; [| exact (conj LEN BA)];
            assert (ZM : 0 <= zmin n PLAN_MAX) by (unfold zmin, PLAN_MAX; destruct (n <? 256); lia);
            pose proof BA as BA0; unfold buf_apart in BA0; destruct BA0 as [B0 | (_ & B1 & _)];
            [ rewrite B0 in LEN; destruct ents as [| b0 ents]; [| cbn in LEN; discriminate LEN];
              apply bytes_at_nil; pose proof (bv_unsigned_in_range 64 a1) as R; unfold bv_modulus in R;
              change (2 ^ Z.of_N 64) with (2 ^ 64) in R; lia
            | apply (bytes_at_transport psegsUS _ m m1 _ _ SRC MU2); cbn [disjoint_from]; split; [| exact I];
              rewrite LEN; lia ])
    end.
    specialize (CT1 ltac:(intros x Hx; change (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]))
                            with 1536 in Hx; unfold PLAN_TAB in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CL1 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CP1 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    clear CT CL CP EN MU2 SC0.
    match goal with |- context [MS _ _ _ _ _ ?mm _] =>
      pose proof (munch_refl [(addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent - 1054208 + 1536));
                              (addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU3;
      pose proof (wmono_refl psegsUS mm) as WM3
    end.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    rewrite (mask_n_eq a1 n HN).
    set (NN := if bv_unsigned a1 =? 0 then 0 else n).
    set (n2 := if NN >? 256 then 256 else NN).
    assert (HNN : 0 <= NN < 2 ^ 64) by (unfold NN; destruct (bv_unsigned a1 =? 0); lia).
    eassert (CONT : _); [ | if_cases K1; zify_cond K1;
      [ assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 NN)
          by (f_equal; unfold n2; replace (NN >? 256) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia);
              reflexivity); rewrite <- E0 at 1; clear E0
      | lstep; assert (E0 : Z_to_bv 64 n2 = Z_to_bv 64 256)
          by (f_equal; unfold n2; destruct (NN >? 256) eqn:E; [reflexivity | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]); rewrite <- E0 at 1; clear E0 ]; exact CONT ].
    all: assert (HN2 : 0 <= n2 <= 256) by (unfold n2; destruct (NN >? 256) eqn:E;
                                           [lia | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]).
    all: assert (MODEL : sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0) =
             with_plan s (firstn (Z.to_nat kind) (s_tab s) ++
                          (if n2 =? 0 then nth (Z.to_nat kind) (s_tab s) []
                           else upd_range (nth (Z.to_nat kind) (s_tab s) []) 0 (firstn (Z.to_nat n2) (map bv_unsigned ents)))
                          :: skipn (S (Z.to_nat kind)) (s_tab s))
                       (setz (s_len s) kind n2) (setz (s_pos s) kind 0))
           by (unfold sysm_plan, NKINDS, PLAN_MAX;
               replace (kind >=? 6) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia); reflexivity).
    all: lstep.
    all: if_cases K2; zify_cond K2.
    all: try (exfalso; clear - K1 K2; lia).
    all: pose proof (sys_cells_wf _ _ _ _ SC1) as WFs.
    all: destruct WFs as (_ & _ & _ & LT & FT & _).
    all: match type of CT1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CT1 end.
    all: pose (ko := (256 * Z.to_nat kind)%nat).
    all: assert (HK0 : (ko <= 1536)%nat) by (unfold ko; lia).
    all: assert (HK1 : (Z.to_nat n2 <= 1536 - ko)%nat) by (unfold ko; lia).
     
    2: destruct (rw_cells_CB_split2 psegsUS _ _ 1536 _ ko HK0 CT1) as [CTa CTb].
    2: destruct (rw_cells_CB_split2 psegsUS _ _ (1536 - ko) _ (Z.to_nat n2) HK1 CTb) as [CTm CTp].
    2: clear CTb.
    all: subst kind.
    all: rewrite MODEL.
    2: lstep; lstep; lstep; lstep; lstep; lstep.
     
    2: assert (A1 : bv_unsigned a1 <> 0)
            by (intro E; assert (E2 : NN = 0) by (unfold NN; rewrite E; reflexivity);
                assert (E3 : n2 = 0) by (unfold n2; rewrite E2; reflexivity); clear - K2 E2 E3; lia).
    2: destruct (ENm A1) as (SRC & LEN & BA).
    2: assert (NNn : NN = n)
            by (unfold NN; replace (bv_unsigned a1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A1); reflexivity).
    2: assert (N2z : n2 = zmin n PLAN_MAX)
            by (unfold n2, zmin, PLAN_MAX; rewrite NNn, Z.gtb_ltb; destruct (Z.ltb_spec 256 n); destruct (Z.ltb_spec n 256); lia).
    2: pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
    2: rewrite LEN, <- N2z in SB0.
    2: pose proof (bv_unsigned_in_range 64 a1) as AR.
    2: unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
    2: unfold buf_apart, PLAN_TAB, SYS_END in BA; rewrite <- N2z in BA.
    2: rewrite <- (Z_to_bv_unsigned_id a1).
    2: eapply (memcpy_ZnPS _ _ F fc) with (Sr := bv_unsigned a1) (n := n2) (src := ents);
            [ lia | lia | lia | lia | lia | exact SRC | rewrite LEN, N2z; reflexivity | exact CTm
            | destruct BA as [BA | (BA & _ & _)]; [lia | unfold ko in *; lia] | exact MI | ].
    2: intros t0' t1' t2' a1' a2' a3' a4'' a5' a6' a7' t3' t4' t5' t6' m' MUm WMm MIm DC SB; clear BA A1 ENm.
    2: fix_ret.
     
    2: pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG FR) as FR2;
          specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside];
                                split; [destruct SEP; unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CL1) as CL2;
          specialize (CL2 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CP1) as CP2;
          specialize (CP2 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTa) as CTa2;
          specialize (CTa2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CTp) as CTp2;
          specialize (CTp2 ltac:(intros x Hx; destruct Hx as [Hx _]; cbn [outside]; split; [unfold ko in *; lia | exact I])).
    2: assert (ST2 : stk psegsUS m' lo (bv_unsigned sp + -32))
            by (eapply stk_transport_mrd; [exact ST | exact MUm | exact WMm |];
                intros x Hx; destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko)) as [L1 | L1];
                [left; cbn [outside]; split; [unfold ko in *; lia | exact I] |];
                destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1054208) + Z.of_nat ko + n2)) as [L2 | L2];
                [right; apply (rw_cells_mrd _ _ _ x DC); cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia;
                 unfold ko in *; lia |
                 left; cbn [outside]; split; [unfold ko in *; lia | exact I]]).
    2: match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MU3w : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [clear - Hx HN2; lia | exact I])
          end end.
    2: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
    2: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
    2: pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
    2: pose proof (wmono_trans psegsUS _ _ _ WM3 WMm) as WM3t.
     
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ DC CTp2) as M1.
    2: pose proof (rw_cells_CB_merge2 psegsUS m' _ _ _ _ _ CTa2 M1) as M2.
    2: replace (ko + (Z.to_nat n2 + (1536 - ko - Z.to_nat n2)))%nat with 1536%nat in M2 by (unfold ko in *; lia).
    2: unfold ko in M2.
    2: rewrite (plan_row_eq (s_tab s) _ ents (Z.to_nat n2)) in M2;
            [| eapply Forall_impl; [| exact FT]; intros r Hr; exact (proj1 Hr) | rewrite LT; unfold NKINDS; cbn; lia | lia
             | rewrite LEN, N2z; reflexivity].
    2: replace (n2 =? 0) with false by (symmetry; apply Z.eqb_neq; intro E; apply K2; unfold n2 in *; rewrite NNn in *;
                                           first [exact E | destruct (n >? 256); lia]).
    2: clear MU MU3 WM WM3 MI FR ST CL1 CP1 MUm WMm MG MUw MU3w CTa CTp CTm M1 DC CTa2 CTp2 CT1 SB SRC K2 HK0 HK1 ko.
    2: rename MUt into MU; rename MU3t into MU3; rename WMt into WM; rename WM3t into WM3; rename MIm into MI;
          rename FR2 into FR; rename ST2 into ST; rename CL2 into CL1; rename CP2 into CP1; rename M2 into CT1.
     
    1: replace (n2 =? 0) with true by (symmetry; apply Z.eqb_eq; unfold n2; rewrite K2; reflexivity).
    1: rewrite tab_set_same by (rewrite LT; unfold NKINDS; cbn; lia).
     
    all: pose proof (conj CT1 I) as CTK; clear CT1.
    all: match goal with |- context [MS _ _ _ _ _ ?mm _] =>
           pose proof (munch_refl [(addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z mm) as MU4;
           pose proof (wmono_refl psegsUS mm) as WM4
         end.
    all: remember (s_len s) as ll eqn:ELL; remember (s_pos s) as pl eqn:EPL.
    all: destruct ll as [|l0 [|l1 [|l2 [|l3 [|l4 [|l5 [|l6 lr]]]]]]]; cbn [length] in LL; try discriminate.
    all: destruct pl as [|p0 [|p1 [|p2 [|p3 [|p4 [|p5 [|p6 pr]]]]]]]; cbn [length] in LP; try discriminate.
    all: cbn [map] in CL1, CP1.
    all: match type of CL1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CL1 end.
    all: match type of CP1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CP1 end.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep; lstep; lstep; lstep; lstep.
    all: release_frame FR ST (bv_unsigned sp).
    all: apply evt_done; eexists; unfold sys_post.
    all: do 15 eexists; split; [reflexivity |].
    all: split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |].
    all: refine (sys_cells_plan psegsUS AddrUS.d_fabsent _ _ _ s _ _ _ _ (magree_of_munch psegsUS _ _ _ MU3 WM3) _ SC1 _ _ _).
    all: lazymatch goal with
      | |- sys_wf _ =>
          apply sys_wf_plan;
          [ exact (sys_cells_wf _ _ _ _ SC1)
          | first [exact LT | rewrite tab_set_length by (rewrite LT; unfold NKINDS; cbn; lia); exact LT]
          | first [exact FT
                  | apply tab_set_Forall; [exact FT |];
                    match goal with |- _ /\ Forall _ (upd_range (nth ?k _ _) _ _) =>
                      pose proof (proj1 (Forall_nth _ (s_tab s)) FT k [] ltac:(rewrite LT; unfold NKINDS; cbn; lia)) as RW;
                      cbv beta in RW; destruct RW as [RW1 RW2];
                      split; [rewrite length_upd_range; exact RW1 |
                              apply Forall_upd_range; [exact RW2 | apply Forall_firstn_l; apply bytes_range_l]]
                    end]
          | reflexivity | reflexivity
          | unfold setz; apply tab_set_Forall; [exact FL | unfold PLAN_MAX; lia]
          | unfold setz; apply tab_set_Forall; [exact FP | lia] ]
      | |- forall a, _ =>
          intros a Ha H1 H2; cbn [outside]; repeat split; try exact I; clear - H1 H2; unfold PLAN_TAB in *; lia
      | |- rw_cells _ _ _ [CB _ _] =>
          refine (rw_cells_magree psegsUS _ _ _ _ _ (magree_of_munch psegsUS _ _ _ MU4 WM4) (proj1 CTK) _);
          intros x Hx; match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
            change (Z.of_nat (cells_size cs)) with 1536 in Hx end;
          unfold PLAN_TAB in Hx; cbn [outside]; split; [clear - Hx; lia | exact I]
      | |- rw_cells _ _ (_ + 16) _ => exact CL1
      | |- rw_cells _ _ (_ + 40) _ => exact CP1
      end.
Qed.

Theorem tramp_sysm_planSU_spec : TrampSysStmtSU.tramp_sysm_planSU_stmt.
Proof.
  unfold TrampSysStmtSU.tramp_sysm_planSU_stmt, tramp_sysm_plan_stmt. intros until ents. intros PRE -> HK -> HN EN.
  pose proof PRE as PRE0.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof SC as SC0.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & _ & _ & _ & _ & CT & _ & _ & _).
  destruct WF as (_ & _ & _ & _ & _ & LL & LP & _ & _ & FL & FP & _ & _).
  unfold entry_ms.
  lstep. lstep. if_cases K; zify_cond K.
  -  
    assert (KC : kind = 0 \/ kind = 1 \/ kind = 2 \/ kind = 3 \/ kind = 4 \/ kind = 5) by lia.
    destruct KC as [EK | [EK | [EK | [EK | [EK | EK]]]]];
      [ eapply (plan_lt6_0 kind EK) | eapply (plan_lt6_1 kind EK) | eapply (plan_lt6_2 kind EK)
      | eapply (plan_lt6_3 kind EK) | eapply (plan_lt6_4 kind EK) | eapply (plan_lt6_5 kind EK) ];
      eassumption.
  -  
    remember (s_len s) as ll eqn:ELL. remember (s_pos s) as pl eqn:EPL.
    destruct ll as [|l0 [|l1 [|l2 [|l3 [|l4 [|l5 [|l6 lr]]]]]]]; cbn [length] in LL; try discriminate.
    destruct pl as [|p0 [|p1 [|p2 [|p3 [|p4 [|p5 [|p6 pr]]]]]]]; cbn [length] in LP; try discriminate.
    cbn [map] in CL, CP.
    pose proof (proj2 (rw_cells_app psegsUS m _ _ _) (conj CL CP)) as CLP.
    clear CL CP.
    assert (CB48 : rw_cells psegsUS m (addr! (AddrUS.d_fabsent + 16)) [CB 48 (cells_bytes
                  [C4 (Z_to_bv 64 l0); C4 (Z_to_bv 64 l1); C4 (Z_to_bv 64 l2); C4 (Z_to_bv 64 l3); C4 (Z_to_bv 64 l4);
                   C4 (Z_to_bv 64 l5); C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1); C4 (Z_to_bv 64 p2); C4 (Z_to_bv 64 p3);
                   C4 (Z_to_bv 64 p4); C4 (Z_to_bv 64 p5)])]).
    { refine (rw_cells_same_bytes psegsUS m _ _ _ _ _ _ CLP).
      - split; [| exact I]. cbn [cell_wf]. rewrite cells_bytes_length by (cbn; tauto). reflexivity.
      - exact (app_nil_r _).
      - reflexivity. }
    clear CLP.
    unfold SYS_END, PLAN_TAB in SEP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp);
                            (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))]%Z m) as MU.
    pose proof (munch_refl [(addr! (AddrUS.d_fabsent + 16), addr! (AddrUS.d_fabsent + 64))]%Z m) as MU3.
    pose proof (wmono_refl psegsUS m) as WM.
    pose proof (conj CT I) as CTK. clear CT.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
     
    match goal with |- context [MS _ _ _ _ _ ?mm _] =>
      assert (CZ : rw_cells psegsUS mm (addr! (AddrUS.d_fabsent + 16))
                     (map (fun v => C4 (Z_to_bv 64 v)) zeros6 ++ map (fun v => C4 (Z_to_bv 64 v)) zeros6))
        by (refine (rw_cells_same_bytes psegsUS _ _ _ _ _ _ _ CB48); [cbn; tauto | reflexivity | reflexivity])
    end.
    apply rw_cells_app in CZ as [CZL CZP].
    apply evt_done. eexists. unfold sys_post.
    do 15 eexists. split; [reflexivity |].
    split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
    replace (sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0)) with (with_plan s (s_tab s) zeros6 zeros6)
      by (unfold sysm_plan, NKINDS; replace (kind >=? 6) with true by (symmetry; apply Z.geb_le; lia); reflexivity).
    refine (sys_cells_plan psegsUS AddrUS.d_fabsent _ m _ s (s_tab s) zeros6 zeros6 _
              (magree_of_munch psegsUS _ m _ MU3 WM) _ SC0 _ _ _).
    + pose proof (sys_cells_wf _ _ _ _ SC0) as WF2. destruct WF2 as (_ & _ & _ & LT & FT & _).
      apply sys_wf_plan; [exact (sys_cells_wf _ _ _ _ SC0) | exact LT | exact FT | reflexivity | reflexivity |
        repeat constructor; unfold PLAN_MAX; lia | repeat constructor; lia].
    + intros a Ha H1 H2. cbn [outside]. split; [clear - H2; lia | exact I].
    + refine (rw_cells_magree psegsUS _ m _ _ _ (magree_of_munch psegsUS _ m _ MU3 WM) (proj1 CTK) _).
      intros a Ha. change (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))])) with 1536 in Ha.
      unfold PLAN_TAB in Ha. cbn [outside]. split; [clear - Ha; lia | exact I].
    + exact CZL.
    + refine (rwc_at _ _ _ _ _ _ CZP). reflexivity.
Qed.
