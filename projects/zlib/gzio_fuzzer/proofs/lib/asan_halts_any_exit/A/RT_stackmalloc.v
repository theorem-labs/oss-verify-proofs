(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/A/RT_stackmalloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 29 of its 668 lines of code are new or changed and 29 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 7 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs R_sizeclass R_cache_defs R_prim_defs R_glue_defs
  R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc R_thread R_m2s RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep I_lkit
  RT_facts RT_release R_fs_ok R_fs0 R_fs2 R_fs1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_stackmalloc () := KReplay.lz_vm "#$%vI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloK!s~?2!sD=8positive!sKI3!t6@1!u69or!uP:3and!uQ>2le!sB>tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A9R_fs_defs2NFC!tl8not!s?88eq_ind_r!tl<3add!tma6Shadow3SHB!t4=div!w{G1!sh=mul!sC=pow!w&k3fsz!v/h4shad!tdk:frame_addr!xW86!xW%!t=k4NF_0C4!w5&9micromega9SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW2!x?;7div_mod!sG<=mod_pos_boundK!#4;:!~E39Datatypes:comparison00K!sLG2!t484True01!w?_3Lib9LiaTuning9zify_done!td<4list02I!w55:ZM!s1';!vP%!tZ$00K!sRM3!sR6=Ring!sU+5Psatz!v/4!to,3nat!sEC1!taN2!taK6!s{N1!v~B!yR=!sF%!vr76VarMap1t!vd8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'!~E7!su%5eKind!u|=uni!t\?4kind!xU8!t|37!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!y9?!us$!sF=6opti!#3;$!tZC!sIF3!sIE5!vbF5!ulI3!sqF!sJG6!yp<8B!sJ&!sH6!}e-CZ!sT$Checker_sou!zM?bool!#7q=!sF%1!t@A=!t@0!sR6!}=&4f!|$5!#8^$5False00!#<xj5fsz_0!#=nn!#6KK5!sOK7!ynI5!v2p2!v2o4!tip!stl:shad_frame!wRK4!#31=3Pol!#4b-!#M-53!u1a8RT_state5l_FSB!ssj3lay!sqj7l_ACEILC:!su_>!su%ckmalloc4Push;push_pieces!#Ra<of_na!#Ovk7fl_base!v;j8fss_hint!xskfs_of!#Nt<sub!#G^b5Frame=disjoint_from!~wlsm_W!y?u8!y?$cls!#Jn73and!#WD9!#K1$!#C66;ZifyClasses7rew_iff!#P52Peano2l!#U~2!#@A,length!#<O<prod!#Xm3!#IL10!yQj6frames!steiface:FRAMES_MAX!v\B5mkre!#Vg34Znat5Nat2Z6inj_lt!smB8or_morph!#T[77iff_sym!t5>7inj!x4$!sI=9is!#SMB=mod_neg!#S+$!sM+5!t~$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#EgD4K!y_A1!#7%z!ub$!yPk8SEGTOP_A!svj9STACK_WIN!{AkU!sx%TOP!xu<>pow_po!yED:pow!sJ'!#5Mypo!w`b:RT_release;flags_range!#8Bj9!sz%off!tusapar!#e{8:not_eq!~p$!u=j@!#ae+!v>q>kFakeStackSiz!s}b!y=2>!u'%shad_in2!t&p!v/%!wL&_all!t+pE!u0,!t1/!#cd?pos!#SJE!#WrE7!#IG=N02!#B@h5munch!#>z;3app!t7i<!t7$_weaken!syi7outside!sti6sub_fpI!#[@B!#C-+5Lists4List9nth_error!#8Mdstate>startup_grants!#\~C1!td7<!td+_In!sG72I!wQ`1A6RT_sep9geo!tx%!uuj8!ss$_ok!tmbLayout?K_LOW_SHADOW_lo!s{h@K_HIGH!s|'hi!#B?+!~t$8PeanoNat3Nat;lt_ge_casesI!#I78e!#H2k5!#:1$!xGl!#;$%!#G??;!#Kd%_rev!#H4Ce!ssB9not!#H57!#4G,fs!#L`<3snd!#@wt6dw_gen".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Section MoreSep.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
#[local] Notation L := (lay Σ).
#[local] Notation WS := [(shad (l_FSB (lay Σ)), shad (l_FSB (lay Σ) + 0xb09000))].
#[local] Notation WK := [(l_ACEIL (lay Σ), USTACK_TOP)].

Lemma rs_img : forall a n, 0x10000 <= a -> a + n <= SEGTOP_A -> disjoint_from CS_W a n -> disjoint_from WS a n.
Proof.
  intros a n H1 H2 _. pose proof (fsb_grant Σ m HA) as (G1 & _). cbn. split; [|exact I].
  left. unfold shad, SHB, SEGTOP_A in *. pose proof (Z.div_pos (l_FSB L) 8 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma rs_grant : forall b gn a n, In (b, gn) (startup_grants L) -> apart b gn (l_PRB L) 0x2000011000 -> apart b gn (l_FSB L) 0xb09000 ->
  b <= a -> a + n <= b + gn -> disjoint_from WS a n.
Proof.
  intros b gn a n Hin _ _ H1 H2. pose proof (geo_grant Σ m HA b gn Hin) as (G1 & _ & G3 & G4 & _).
  pose proof (fsb_grant Σ m HA) as (F1 & _ & F3 & _). pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & _).
  unfold l_ACEIL, STACK_WIN, rtA_sp0, sp_window_hi in *. cbn. split; [|exact I].
  assert (shad (l_FSB L + 0xb09000) <= 2 ^ 44 + SHB) by (unfold shad; assert ((l_FSB L + 0xb09000) / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; lia); lia).
  assert (SHB <= shad (l_FSB L)) by (unfold shad; pose proof (Z.div_pos (l_FSB L) 8 ltac:(lia) ltac:(lia)); lia).
  unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *. lia.
Qed.

Lemma rs_shad : forall lo hi a n, lo mod 8 = 0 -> hi mod 8 = 0 -> 0 <= lo -> hi <= 2 ^ 47 -> shad lo <= a -> a + n <= shad hi ->
  (forall f k, In (f, k) (frames Σ) -> hi <= f \/ f + fs_size k <= lo) ->
  (hi <= l_FSB L \/ l_FSB L + 0xb09000 <= lo) -> disjoint_from WS a n.
Proof.
  intros lo hi a n M1 M2 H0 H47 H1 H2 _ HF. cbn. split; [|exact I]. destruct HF as [HF|HF]; [left | right];
    unfold shad in *; [assert (hi / 8 <= l_FSB L / 8) by (apply Z.div_le_mono; lia) | assert ((l_FSB L + 0xb09000) / 8 <= lo / 8) by (apply Z.div_le_mono; lia)]; lia.
Qed.

Lemma rs_prb : forall a n, l_PRB L <= a -> a + n <= l_PRB L + 0x2000011000 ->
  (forall c i n', 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some (CkAlloc n') ->
     a + n <= p_ubeg (l_SB L) c i n' \/ p_ubeg (l_SB L) c i n' + n' <= a) -> disjoint_from WS a n.
Proof.
  intros a n H1 H2 _. pose proof (geo_grant Σ m HA (l_PRB L) 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as (G1 & _ & G3 & G4 & _).
  pose proof (fsb_grant Σ m HA) as (F1 & _ & F3 & _). pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & _).
  unfold l_ACEIL, STACK_WIN, rtA_sp0, sp_window_hi in *. cbn. split; [|exact I].
  assert (shad (l_FSB L + 0xb09000) <= 2 ^ 44 + SHB) by (unfold shad; assert ((l_FSB L + 0xb09000) / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; lia); lia).
  assert (SHB <= shad (l_FSB L)) by (unfold shad; pose proof (Z.div_pos (l_FSB L) 8 ltac:(lia) ltac:(lia)); lia).
  unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *. lia.
Qed.

Lemma rs_secmap : forall k0 s0 a n, nth_error (sec Σ) k0 = Some s0 -> s_mb s0 <= a -> a + n <= s_mb s0 + smsz (s_n s0) ->
  (s_quar s0 = false -> a + n <= s_ubeg s0 \/ s_ubeg s0 + s_n s0 <= a) -> disjoint_from WS a n.
Proof.
  intros k0 s0 a n Hk H1 H2 _. destruct (map_geo Σ m HA k0 s0 Hk) as (_ & (G1 & _ & G3 & G4 & _) & Hf & _).
  pose proof (fsb_grant Σ m HA) as (F1 & _ & F3 & _). pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & _).
  unfold l_ACEIL, STACK_WIN, rtA_sp0, sp_window_hi in *. cbn. split; [|exact I].
  assert (shad (l_FSB L + 0xb09000) <= 2 ^ 44 + SHB) by (unfold shad; assert ((l_FSB L + 0xb09000) / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; lia); lia).
  assert (SHB <= shad (l_FSB L)) by (unfold shad; pose proof (Z.div_pos (l_FSB L) 8 ltac:(lia) ltac:(lia)); lia).
  unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *. lia.
Qed.

Theorem fshad_avoid : art_avoid_but_fs WS Σ.
Proof.
exact (art_avoid_gen Σ m WS HA rs_img rs_grant rs_shad rs_prb rs_secmap).
Qed.

Lemma rk_img : forall a n, 0x10000 <= a -> a + n <= SEGTOP_A -> disjoint_from CS_W a n -> disjoint_from WK a n.
Proof.
  intros a n H1 H2 _. pose proof (rta_sp0_range Σ m HA) as Hr. unfold rtA_sp0, l_ACEIL, STACK_WIN, SEGTOP_A in *. cbn. split; [lia | exact I].
Qed.
Lemma rk_grant : forall b gn a n, In (b, gn) (startup_grants L) -> apart b gn (l_PRB L) 0x2000011000 -> apart b gn (l_FSB L) 0xb09000 ->
  b <= a -> a + n <= b + gn -> disjoint_from WK a n.
Proof. intros b gn a n Hin _ _ H1 H2. pose proof (geo_grant Σ m HA b gn Hin) as (_ & _ & G3 & _). cbn. split; [lia | exact I]. Qed.
Lemma rk_shad : forall lo hi a n, lo mod 8 = 0 -> hi mod 8 = 0 -> 0 <= lo -> hi <= 2 ^ 47 -> shad lo <= a -> a + n <= shad hi ->
  (forall f k, In (f, k) (frames Σ) -> hi <= f \/ f + fs_size k <= lo) ->
  (hi <= l_FSB L \/ l_FSB L + 0xb09000 <= lo) -> disjoint_from WK a n.
Proof.
  intros lo hi a n _ _ H0 H47 H1 H2 _ _. pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & _). unfold rtA_sp0, sp_window_lo in *.
  cbn. split; [|exact I]. left. unfold shad, l_ACEIL, STACK_WIN, SHB in *. assert (hi / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; lia). lia.
Qed.
Lemma rk_prb : forall a n, l_PRB L <= a -> a + n <= l_PRB L + 0x2000011000 ->
  (forall c i n', 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some (CkAlloc n') ->
     a + n <= p_ubeg (l_SB L) c i n' \/ p_ubeg (l_SB L) c i n' + n' <= a) -> disjoint_from WK a n.
Proof. intros a n H1 H2 _. pose proof (geo_grant Σ m HA (l_PRB L) 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as (_ & _ & G3 & _). cbn. split; [lia | exact I]. Qed.
Lemma rk_secmap : forall k0 s0 a n, nth_error (sec Σ) k0 = Some s0 -> s_mb s0 <= a -> a + n <= s_mb s0 + smsz (s_n s0) ->
  (s_quar s0 = false -> a + n <= s_ubeg s0 \/ s_ubeg s0 + s_n s0 <= a) -> disjoint_from WK a n.
Proof. intros k0 s0 a n Hk H1 H2 _. destruct (map_geo Σ m HA k0 s0 Hk) as (_ & (_ & _ & G3 & _) & _). cbn. split; [lia | exact I]. Qed.

Theorem stack_avoid : art_avoid_but_fs WK Σ.
Proof.
exact (art_avoid_gen Σ m WK HA rk_img rk_grant rk_shad rk_prb rk_secmap).
Qed.

End MoreSep.

Lemma dsjl_app : forall W1 W2 l, dsjl W1 l -> dsjl W2 l -> dsjl (W1 ++ W2) l.
Proof.
  intros W1 W2 l H1 H2. apply Forall_forall. intros r Hr. apply dsj_app; [exact (proj1 (Forall_forall _ _) H1 r Hr) | exact (proj1 (Forall_forall _ _) H2 r Hr)].
Qed.

Lemma Forall_dsj_app : forall {X} (f : X -> Z) (g : X -> Z) W1 W2 l, Forall (fun x => disjoint_from W1 (f x) (g x)) l ->
  Forall (fun x => disjoint_from W2 (f x) (g x)) l -> Forall (fun x => disjoint_from (W1 ++ W2) (f x) (g x)) l.
Proof.
  intros X f g W1 W2 l H1 H2. apply Forall_forall. intros r Hr.
  apply dsj_app; [exact (proj1 (Forall_forall _ _) H1 r Hr) | exact (proj1 (Forall_forall _ _) H2 r Hr)].
Qed.

Theorem art_avoid_but_fs_app : forall W1 W2 Σ, art_avoid_but_fs W1 Σ -> art_avoid_but_fs W2 Σ -> art_avoid_but_fs (W1 ++ W2) Σ.
Proof.
  intros W1 W2 Σ (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  split; [unfold consts_avoid in *; exact (Forall_dsj_app fst (fun r => snd r - fst r) _ _ _ A1 B1)|].
  split.
  { intros c Hc. destruct (A2 c Hc) as ((X1 & X2 & X3) & X4). destruct (B2 c Hc) as ((Y1 & Y2 & Y3) & Y4).
    split; [split; [apply dsj_app; assumption | split; apply dsj_app; assumption] | unfold pclass_avoid in *; apply dsj_app; assumption]. }
  split.
  { intros c i st Hc Hn. pose proof (A3 c i st Hc Hn) as X. pose proof (B3 c i st Hc Hn) as Y. unfold pchunk_avoid in *.
    destruct st as [|n|n|].
    - apply dsj_app; assumption.
    - destruct X as (X1 & X2 & X3 & X4). destruct Y as (Y1 & Y2 & Y3 & Y4).
      split; [apply dsj_app; assumption|]. split; [intros H; apply dsj_app; [exact (X2 H) | exact (Y2 H)]|]. split; apply dsj_app; assumption.
    - destruct X as (X1 & X2 & X3). destruct Y as (Y1 & Y2 & Y3).
      split; [apply dsj_app; assumption|]. split; [intros H; apply dsj_app; [exact (X2 H) | exact (Y2 H)] | apply dsj_app; assumption].
    - apply dsj_app; assumption. }
  split.
  { intros k s Hk. destruct (A4 k s Hk) as (X1 & X2 & X3 & X4 & X5 & X6). destruct (B4 k s Hk) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6).
    repeat split; apply dsj_app; assumption. }
  split; [destruct A5 as [X1 X2]; destruct B5 as [Y1 Y2]; split; [apply dsjl_app; assumption | apply dsj_app; assumption]|].
  split.
  { destruct A6 as (X1 & X2 & X3). destruct B6 as (Y1 & Y2 & Y3). split; [apply dsj_app; assumption|]. split; [apply dsjl_app; assumption|].
    exact (Forall_dsj_app fst (fun _ => 8192) _ _ _ X3 Y3). }
  split; [destruct A7 as (X1 & X2 & X3); destruct B7 as (Y1 & Y2 & Y3); split; [apply dsjl_app; assumption | split; apply dsj_app; assumption]|].
  split; [apply dsjl_app; assumption|].
  destruct A9 as [X1 X2]. destruct B9 as [Y1 Y2]. split; [apply dsj_app; assumption|].
  exact (Forall_dsj_app (fun r => shad (fst r)) (fun r => shad (snd r - 1) + 1 - shad (fst r)) _ _ _ X2 Y2).
Qed.

Definition fs_push (Σ : rtsA) (k : nat) (g : fsst) (f : Z) : rtsA :=
  mkRtsA (lay Σ) (pr Σ) (ca Σ) (ca_init Σ) (sec Σ) (sec_nres Σ) (aw Σ) (ql Σ) (qg Σ) (dep Σ)
    (match k with 0%nat => g | _ => fs0 Σ end) (match k with 2%nat => g | _ => fs2 Σ end)
    (match k with 0%nat | 2%nat => fs4 Σ | _ => g end) (ia_init Σ) (credit Σ - 1) (live Σ) ((f, k) :: frames Σ).

Lemma fs_of_push : forall Σ k g f k', (k = 0 \/ k = 2 \/ k = 1)%nat -> (k' = 0 \/ k' = 2 \/ k' = 1)%nat ->
  fs_of (fs_push Σ k g f) k' = if Nat.eqb k k' then g else fs_of Σ k'.
Proof. intros Σ k g f k' Hk Hk'. destruct Hk as [ -> | [ -> | -> ] ]; destruct Hk' as [ -> | [ -> | -> ] ]; reflexivity. Qed.

Lemma nbusy_upd0to1 : forall (fl : list Z) i, (i < length fl)%nat -> nth i fl 1 = 0 -> nbusy (upd fl i 1%Z) = S (nbusy fl).
Proof.
  induction fl as [|z fl IH]; intros [|i] Hi Hn; cbn [length] in Hi; try lia; cbn [upd nbusy nth] in *.
  - subst z. cbn. reflexivity.
  - rewrite (IH i ltac:(lia) Hn). destruct (Z.eqb z 0); lia.
Qed.

Lemma filter_len_le : forall {X} (p : X -> bool) (l : list X), (length (List.filter p l) <= length l)%nat.
Proof. intros X p l. induction l as [|x l IH]; [reflexivity|]. cbn [List.filter length]. destruct (p x); cbn [length]; lia. Qed.

Ltac cls_norm := rewrite ?NF_0, ?NF_2, ?NF_4, ?fsz_0, ?fsz_2, ?fsz_4 in *;
  try change (2 ^ 17) with 131072 in *; try change (2 ^ 20) with 1048576 in *;
  try change (64 / 8) with 8 in *; try change (256 / 8) with 32 in *; try change (128 / 8) with 16 in *.

Lemma frames_apart_all : forall FSB c c' p q, (c = 0 \/ c = 2 \/ c = 1) -> (c' = 0 \/ c' = 2 \/ c' = 1) ->
  0 <= p < NF c -> 0 <= q < NF c' -> (c <> c' \/ p <> q) ->
  frame_addr FSB c p + fsz c <= frame_addr FSB c' q \/ frame_addr FSB c' q + fsz c' <= frame_addr FSB c p.
Proof.
  intros FSB c c' p q Hc Hc' Hp Hq Hne. unfold frame_addr.
  destruct Hc as [ -> | [ -> | -> ] ]; destruct Hc' as [ -> | [ -> | -> ] ]; cls_norm; lia.
Qed.

Lemma shad_fsb_end : forall FSB, shad (FSB + 0xb09000) = shad FSB + 0x161200.
Proof. intros FSB. unfold shad. replace (FSB + 0xb09000) with (FSB + 0x161200 * 8) by lia. rewrite Z.div_add by lia. lia. Qed.

Lemma frame_shad_in : forall FSB c p, FSB mod 4096 = 0 -> (c = 0 \/ c = 2 \/ c = 1) -> 0 <= p < NF c ->
  shad FSB + 0x1200 + c * 2 ^ 17 <= shad (frame_addr FSB c p)
  /\ shad (frame_addr FSB c p) + fsz c / 8 <= shad FSB + 0x1200 + c * 2 ^ 17 + 2 ^ 17.
Proof.
  intros FSB c p HF Hc Hp. rewrite shad_frame by lia. unfold shad.
  destruct Hc as [ -> | [ -> | -> ] ]; cls_norm; lia.
Qed.

Lemma frame_shad_in2 : forall FSB c p, FSB mod 4096 = 0 -> (c = 0 \/ c = 2 \/ c = 1) -> 0 <= p < NF c ->
  shad FSB <= shad (frame_addr FSB c p) /\ shad (frame_addr FSB c p) + fsz c / 8 <= shad (FSB + 0xb09000).
Proof.
  intros FSB c p HF Hc Hp. pose proof (frame_shad_in FSB c p HF Hc Hp) as (S1 & S2). rewrite shad_fsb_end.
  destruct Hc as [ -> | [ -> | -> ] ]; cls_norm; lia.
Qed.

Lemma frame_shads_apart_all : forall FSB c c' p q, FSB mod 4096 = 0 -> (c = 0 \/ c = 2 \/ c = 1) -> (c' = 0 \/ c' = 2 \/ c' = 1) ->
  0 <= p < NF c -> 0 <= q < NF c' -> (c <> c' \/ p <> q) ->
  shad (frame_addr FSB c p) + fsz c / 8 <= shad (frame_addr FSB c' q) \/ shad (frame_addr FSB c' q) + fsz c' / 8 <= shad (frame_addr FSB c p).
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#%Ldp%1p%2p%3p%4p%5p%6p'2g0000S10Q!s%-g000NS11!s1&hS12f4g001HS13g001fS14Q!s%Cg002KS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1!s$%S1=O1S1>O2g0030S1?O3g003NS1@Q!t`$f4Q1?O3Q!s6/3!t@$!t8&AO3!s@05O1O3O2O2S1BQ1Bg003hS1Cg004CS1DQ1?f4!t=$4_S1E!u_$5;S1Ff6O1!s]%GQ1GQ1@g006FS1H!t+&8f7O3O1Q!s7+6f5O3O1!sr$6_S1I!v^%7=S1JQ!s%'g007ZS1Kg008cS1Lf:!ts$!v8$MO2O2!uD'!vs<9@S1NQ16!vQ'!s$1S1OO2S1Pg009eS1Qf9g00:BQ1A!t#$N!t9$O1O2S1RO2S1SO2Q1Qf7Q1Lg00:_S1Tf9O1Q1MO2S1UO2S1VO2!y-$@Q1DQ1Jf0Q1LQ1Tf:!sM+W!uj$;kS1Xg00=5S1Yf;f9!v?%S1ZO2!sa%Q1ZQ1UO2f0O2O2i201zpB0120Q!vK$!vC'PQ1Qf8Q1R!v-%Qf6!t@&8!t@&!s>%!ta,!s%1KQ1Lf;!sO&Q!v-%[Q1Qf:!sy-8Q1W!xL%\!s0$S1]f0!tv'f0!tu$Q1\O2O2!tq'!z/'9!z?29Q!z2-9!z2/!to']!ti'[Q!w7%VO2S1^!v5,^!t>/f4!sr&:!t7&!v:%?!s+$C!sY$?f:O2S1_Q1Ef:Q1Ff0!zj%!t?$!zN'1f<!z_1;f:!z_%!vW??!vW1`Q1Qf2!vW$S1a!vZ%<!wU&2!xo+b!vi%cQ1bO2!su'!sa$=!w:-;!s^&=!s^+d!s^%e!v$,eQ1dO2S1fQ1c!y;%13HnepB1121i222Hp!s2$2i231c!wa$3!v4,9O2Q1Ef9Q1FQ1?!v25Q1?f;!v31:f9!v3-!s9$<!xO2<!xO$S1g!s6,!xR'S1h!vm6`Q1Q!ww$!vT$i!vT0!tf$!uu&j!uu%kQ1jO2Q!u}+fQ1k!xw$7!t?&=!xw>=O2S1lQ1Ef=!xw:Q1?f1!}@%m!un,?f>!x{EC!x{1nQ!uC'@Q!u3'o!u3&!s\%nQ!y;'?Q!y+'p!xL,p!y7&o!|f%!xB%42Hq!s2$4i252c'!xC$5!uX,<O2S1qQ1Ef<!xF>!vA$S1r!xJ/>f=!#78'>HS1s!sQ$!si%!vc0?O2S1tQ1Ef?!#4J$!~R%f1!#74,=O1S1uO1S1vO1S1wg00>dS1xO6!sn,>O2S1yQ1Ef>Q1w!tt%!tC<AO2S1zQ1EfA!tC/S1{f6Q1wQ!t%1@O2S1|Q1Ef@!t%&S1}!y%'3Q!#<;$~!#5lAE!x>020!x>$S21Q1QfBQ1Lf0!zX%22!t/$23Q2!sT$JQ!sJ%AQ!s@'4!xC+24!sK%23!u:,g00@1S25fDQ1>!sP&?fDO2S26!s3%!s>$S27!s4'2fF!s9$!y,$000!s+%g00@bS28!u/&!sn&EO2S29!s`'!t~$:!s4'LfG!s9&;!sq4ASS2<fF!sq&!yQ+M!yQ%2=O1S2>!yQ&G!vS$QQ1MQ2;O2Q12!t#+?O2O3!s{+B4S2@!sB$g00B[S2Ag00C5g00C[O2S2BQ1E!tv'eS2CO!#4]+Q2?O2Q1EQ2!#6s&g00DAS2Dg00D]S2EfH!tB&FeQ2FQ2<fI!vo&!u4+>!u4&GO1S2!{_'J!u4'>Q1LfJ!vx&Q12!s2&S2I!u;,Q2@!s=$Q!tz,>!tz$J!tz0IO2S2K!t}$I!sw'2DQ2EfK!sz&LeQ2Lp-!#Dz/!s%/g00F1S2Mg00FQS2Ng00G=S2Og00GiS2P!sI%HRS2Qg00I1S2RO1O2S2Sg00IPS2Tg00J<S2UQ10Q!sV$Q2RO2S2V!s4'Q!s%-RO1O1S2WO1S2XO1O2O3g00JeS2YO2S2ZO2Q2MQ2NQ2OQ2VQ2Z!wF$KQS2[Q2NO1O3O3S2\g00L1S2]!s:$g00LQS2^!t;$!s+,g00LoS2_Q10f8O!#GT$MMS2`Q10O1O4f2Q!sC%6O2O4f1!sb'!s:$5O2f3!s2&7O2O4O4S2ag00MkS2b!sh$g00NIS2cg00NmS2d!s;'OXS2eg00P7S2fQ2fg00PWS2gQ2cQ!sL&Q2eQ!sB$Q2gg00Q7S2h!sB;[S2i!sB:R?S2j!u`%RjS2k!z:%O2S2lg00SMS2mQ!s<&?O2S2nO4g00T4S2oO7O6g00TTS2pQ2fO1Q!t49Q!t/'U6S2q!sq$4Q1N!#IO%O2S2rQ2mg00UYS2s!sQ%V<S2t!vi$lQ!sZ&7O2O3!s3'N!#J8+O2S2uO3O4Q!ta$8S2vQ!t_+!vM;V_S2w!t{9!u:>Q2ng00WCS2x!tW-!u@/y!tU&g00WjS2z!sr7f:O6O7S2{!tuB!s=<h!u/V!x1%MO2S2|Q2mQ2n!vO'6Q!x,GQ!wk$Q!wf$Q!wa&|Q!x=,5!uv%}O3Q2y!wT0~!wTEXNS30!ubmn!uW4!slW!xN+!uQ%31!s|$!s<%6O2S32!t/+S33O7!x<D!t<@u!u&0S34!su+!v8;!su@s!s+@!u;%5O2S35Q!wz%!y6%OO2O3S36!xP'n!s?'!#Qr-v!#QJ'37O2S38O3O3S39!s[&31Q2|!s9%:!s0$S3;Q2x!tJ&!sM,2!sM+<!ul&!uJG3<!sz&=Q2xQ3:!wJ'7O8!s$'g00Y2!so,gO2S3>g00YTf0f2Q2Ag00ZFS3?g00ZfS3@O2Q11Q!s6$[Ff0f2O2Q3@O3dg00\!#QG$!#H8$4S3Ai264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#B+$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=i2>4__x6!s4$>i2?4__x7!s4$?i2@4__x8!s4$@i2A4__p!t>%A!#=K=Q2Gg00\QS3B!#>m%!#?I$6!#?I'f8O2f5!#?6+S3C!#F5+7O2f9O2S3DQ2=Q!sj28!#BC'f4!sN%!sj,EQ1@Q1r!sY35f6O3!s;+S3F!w[%!ss%?O3S3G!#G#7!s_$!#Fv%3H!#N^%!zV%IO2S3J!#XT%MO2O2S3K!#DS%JQ!s@%8!s@+L!#Fw'3L!sK%3K!#F52!s+8129!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1EQ12fM!#79$3!s-%Q1LfM!#D6$3MfM!sG&>O2fIfJ!sC&!sM$Kf3f5f6f;fHO>i2B7__arith!z1$B!#JG>!uQ%!vO&Q!vA%NQ1QfI!v#+O!vA,!s@$H!s@+P!vA,P!vA&OO2O2ei2C2H4!tL$Ci2D2H3!s2$Di2E2H2!s2$Ei2F2H1!s2$Fi2G2H0!s2$Gi2H1H!s1$Hi2I6__sat!sA%Ii2J!s6%!s]%J!#Sl&g00\nS3QO6!s>$!t/%!|F%!{^%4f>f0f7f2O!{|%Hf0O1!#UN+=!#Zw-=!#Zw3!#Pq$!#Ur$3R!s6,!#Ur'3S!w%?A!w%/S3T!#Sb'>!#Sb&3U!#Sb-3T!#S]%!#YF'=!#YF%!#VO'3V!s^%W!wG,WQ3VO2S3XQ3UO2O2f!|W'?!u/&Y!#PR&A!s+$CQ!#Rf%!#VK,S3Z!u?$!#V<,Af@O3O1S3[O!#V?0!#PZ'!u9&\!u9/20!#Uu'A!#Uu&3]!t{,]!s;$S3^Q3!#_`%1!wq$1!w}'5S3_!tr$!#Sj&FQ1AO1S3`O!#Uh6A!#[10@f?!u'%!tR$!#TF;BO2S3bQ1EfB!#TF/3cf7!#TF&S3d!sW$!#Tm$!#T?&3e!s}&3`Q3cf2Q1>g00^<S3f!#Ty%!sV'!#NN%!w@%!#Td?!#Q4$!y9$g!#T]$3hQ1QfDQ2!tA$!s8$j!s3&k!yB'gQ1Q!xA$RO2S3lO2S3mQ1QfC!#\s&!vT$n!yM&o!u4%!#ZG+3pQ3oO2Q3j!uv,!#Vj,<O1S3q!u+3!tf'1L!uI$!t$$r!t$%sQ3rO2S3t!sN$!tX&!u%%uO2S3v!tH,v!#VL$3s!tH-25!#Ut%S3w!wk&FO2S3xQ!#V?-H!#V?5S3yQ28!#Ti&3z!sd&GO2S3{Q!#V5-!#5/$S3|!sg3}p-0!s%%!#;]0!#PI-TQ!#QJ%V!s/%g00_IS3~!s1%`2S40!vZ'6O1O2S41!#Qh&XO2S42O3!s6'WO2S43O3O3Q2Y!y<$!#QE'Q!#Q;%!#Q0-!#PF%4O2f2Q!#P~+1!s>&3O2O4S44Q!#PW%!#EK;!#LSWQ2xQ!#F]'Q!#L496O6S45O7S46!#FyC!tT:!t#97O6S4!#D;A31g00`[S48!#Ex&wO2S49!#D='S4:!#Gh_!#F2-!#EP%!#G<'!t?%AO2S4;Q!#F}%4<!#FV,!#GZ'9O1S4=O2S4>!sL%?!vsB8O6S4@!#FL$Q3>Q3A!#E>$!#E2$!#E%$!#Dy$!#Dq$!#Di$!#Da$!#Cy$i2K4__p!|q%Ki2L4__p!#E9$L!{X9!#5w'3O2S4Af4O2S4BQ1Cf6Q1Ef3!vz&CO2S4D!#Bc82f3!#4|&4E!#?=$4FQ1Qf4!#;S'MO2S4!#_d$JQ4E!#4v%37O2S4HO2S4IQ1Qf5Q4=O2O2S4JO2f8!#B]3!#BK<A!s+$K!s+$Lf0!#6s83|!tu+KQ!tE%LQ1QfE!tE&!s,$!tr'K!u?&MQ1Q!#b<%O2S4NO2Q3xQ1EfE!#B{$EfFQ3|!#Bt$4O9!#Bc$!#@P$!#@F%3ng00aBS4OO6!#mA'!#@N'4!#@T&!#@N,@f0f9f4!#@N0!#=v&!#?o'4P!#7c,5O1Q!#<44!sR&1S4Q!#<97!#A2'1Q3aO2Q3dQ!#;4'4Q!#;4%3Q1uO1S4Rg00bPS4S!#;<04R!#;<9!#:V2!tt&1RO2S4TO2S4U!#:[/!t{,V!yG&!#wr$4X!#9>'4XQ4W!#:`<;O1S4Y!tP-t!s[$UQ3uO2S4!#zP+4Z!#:-53wQ3yQ3zQ!#8kWQ3!uq$!#8a%!~}$[Q42O3Q!#8F9S4\!#8I'!#7qD!#6eD!#5I~Q!y|,O2S4]!#5N'^!#5N68O1S4_O2S4`!sL%a!#5N&!#53`!#5'$!#4{>4BQ!#4S'!#3u2!|3'7O2S4bO2S4c!#3z%_!y}%d!#3zm4KQ!t2%e!#3g%!t2$!s,$Q!#3J/4R!#3JG4Vg00c]S4f!#3J]n2001000010211000!s'$!sFH!s|%2f;f0f4!#Mp::!#Mp-:!#Mp8;!sJ/;!sJ,!#Mj>=!#Mj/4gQ!#|f$!#MH':!#MH%<!#MH&4h!x@%iQ4h!#7x+!s^$;!s^-9!s^&;!s^+!#LM$4k!#3/+kQ4jO2Q4iO!#M}%g!#Mp3!#zc'!$'69>!#Kv0=!$'G$O!#}933T!#M^'>!#M^&4l!#|J$!#Oc&3XQ4lO!#M[0!xf%3S4m!#=c+;O2S4nQ1Ef;Q!#M]6A!#|2$!td,<!$%x$S4oO!#Rf0?O3S4pQ1@Q3RQ3SO2S4q!u063l!u0'!#K>%4r!#K3%!u0-r!vc$9!#:j+!t'$s!$%9/!#QL%!tx-!$$t$4tQ!#QM3!#Q3$!tI'B!tI+u!tI&!#Q;%3^Q4uO!#Q07!#;w2!$#l%S4v!tT2!tz$!#;m&!#Pt1{f1!#PP'4wQ1}!#P>+1!#B?,CO2S4!~U$C!#Q8/4yf6Q1>Q!#P]&!#Q\%!#Lf%S4z!#P`;!#N2$D!un+{!s0$S4|!sC$h!#;=%}!{4,}!#N]$4~Q4{O!#<02!#Ob5mQ3iO2S50!#~p'!#Ou$CQ!#Oj%51!t'+51!#Ou$52Q5!uU-!#<Eb42!#<H&1!#<8%!#MZ>!#M&[45!#;eA2Q48Q!#K%-53!#LgZ!#N=E1!#;x'!t9$!#l~C4@!u5B=!#=t+!#Ks+1Q!#K`%55!#jh/!#=5z1Cf4Q4CO2S5!{P$4Af6O2S57Q1@f8!z6,!#J\$5!#J\/58!s@$IQ1Qf4!#JF&59O2!#=Hf!#I~$F!#I~2!#Is$!$0,&S5:O2Q1E!#W\%Q29!#=O,4f3!#Is9Q!#In8!#c>6!#=J$!#<L33YQ4PO2S5;!#7@+@!#`w$5<!s6,!#J7'5=!#<<3n!#5|'@!#34&5!#7Q$!sH,!#`N$!#;d'?!#;d%A!#;d&5?!s^%@!~Q,@Q5?O2S5AQ5>O!#bf-A!tm&B!#;t3!#^j&!#bf+5CQ1@Q4t!#:'+CfBO3O1S5D!#8?'!#5&$!#Jk%!#;l%C!#;l&5E!ta,E!#bL$5F!#59'!#bL35G!tX$!$65%!#;e$S5H!#8@3!u8$I!#;l-BfA!tg%J!#8T'3`Q4yf1!#7g&S5KQ4z!#8O229Q1EfE!#8E/5Lf8!#8E-26Q1E!$5q%O2!#7:;!#QR%lO2S5!#QR%2!u6$NO2S5O!s3&P!v&$!z}&!s9%QO2S5R!vG,R!s>&SQ5OO!#_|/!#_Y$S5T!#:W%HO2S5UQ27Q!|J$!#_++5VQ28!#_J&5W!sU&IO2!#_j/!#q+$S5X!#_j15YQ2<fJ!sD&ZQ!$6d'K!u^$QQ1MQ5XO2Q12!sj+[!#sS,5\Q2@!s@$Q2CO3S5]!#<Z'Q5[!}a$Q5[!}s+^!$4F%!#ok$S5_eS5`Q5_Q2<!#pw%S5aQ!$6''N!tS'>Q1LfN!w]+2!s2&S5b!tZ/cQ2@!s@$Q2JO3S5d!tZ-b!tZ&b!#=i&5e!tZ&O!sq&feS5gQ5f!#wX?!#P=+2a!#;+C!$/+BQ!$,WE!$'BBQ!$'=m4;Q2mQ4;!$'=+!$&4F!$%_g55Q4>O3Q2xQ!#`0,!s^E4?!s^+!#<-1!s$%!#<4W=!s+$>!s+$?!s+$@!s+$!#}c?3CQ3DQ!#|K$5I!#|K+3FO2Q!#|%43H!#^<$5hQ1Qf7!#<;'i!#;?'!s@%8!s@+j!#3=+j!sK%5iO!#<h4!s+5!#{e^Q!}_&k!s-$Q1LfQ!#<g$5kfQ!sG&>O2fMfN!sC&!#{e1LO>S5l!#='$!#;X3!s%%KQ1LfP!#Pn/5m!v<&nQ1QfM!uz+o!v<,!s@$L!s@+!#pp+5p!v<&oO2O2e!tI$C!s+$D!s+$E!s+$F!s+$G!s+$H!#>l6!#>_;Bf0f;!#aO7A!#>>-q!#aO1!#;70!#aB$S5r!#;73!#aE,!#;$010!#:@,!#:d0sf7!#:d-!#LO%!#6,'!#b%&5sf2Q4RQ!#at&!sN'!#at/!#;4-!#:a$!#YA%TO2S5t!#:l$!#aL%5u!w<,u!#aL$!#:f/!sx%!#aD-!su%!#;{&1L!t=$!yx$v!sx%wQ5v!xP&tQ!#;v$x!t3,x!#;v%yQ5w!t6-5TQ5VQ5WQ5Y!#LM`[!#LM<S5z!#LP~!#LP-!#`T$4RO2S5{!#5''!#7-B!#Kgd!#6Q%aQ4`O3S5|!#6T5!#K\~Q1Ef3!um&}O2Q!#KY04d!#`H$!#K5j!#4--!#@p$OO2S5~!#4#$60Q1QfH!#nS55~!#b4$61Q1QfG!#b4%O2Q1E!#C;%Q3{fGfHQ5X!#b+@Q4fO6!#3u/!#az6!#3u5!#aze=f0f6!#4s2h!#4a1!#]c$!#]Y&!#n}6!sO%!#]^%!#]M&4pQ!#]574TO!#]5%!#3E%62!#m`%!#]5+6!vj$f9Q!#]$A!tG&!#],$63!#],:!tA'B!tA+4!tA&!#],+64O!#],8!#\n2!#pJ&!#\s,!#\X-4QQ4yf6!#6_-!#\4&!#6_$S65!#\4;!#q=$D!tu+6!s0$S67Q!#\%&4~Q66!#6ZE4U!#[v$68!#[v$!#[d&52Q68O!#[YM!#5FO!#Z#D!#Y6q^!#Y6,!#oH$69!#4X~!#4X'56!#4G-!#X`%cQ!#X`$!#o+$6:!#4Qh!#nw$F!#nw/!#XN+4R!#XNJ!#3q&!#XN[!#XC$5<Q!#W|7!|s'@!z|+;!#>J%!#WL%5AQ6;!~6$0Q!#W41!#Vv$63Q!#Ve,67Q!#VK&5F!{[+!#V@36<Q!#V-2!}X'A!#Au+!#Ua-4QQ5Lf8!}X'S6=!#UJ-!}['>!#UM;!#A4$F!u]+?!u]&!#U#%5SQ6?!}XF5tQ5NO2S6@!#@\$6AQ!#V#,!#A?%6BO!#A+&6B!#AJ$6@O!#A%M!#zxq!#@_:!$2DCQ48Q!#@T6!#P:\69!#@/$6C!#P=0!#zw~!#zw%1Cf6Q5}!#9b-6:!#yH%!$/Uk!#?b$G!#?b2!#?W$H!#?W+5UQ1EfG!#N?$!#?W+!~dC!#LNV!#L<36<Q!#L&2!}3'!#Lq'6D!#L20!#;g$1!#;g'65Q6=Q!|~+!|7/6AQ!#Im&5y!{_<Q5ZQ5\Q5]Q5^Q!#\6$5aQ5cQ5dQ5eQ!#Zl~!#Zl~!#Zlj]Q2mQ4]!#Zl~!#Zl3!}J&a!#ZaG!#K$$!#=N1!#ZV~!#ZVB6D!#ZVGbO2S6EQ!#ZV$!#>1%!#=<$!}^$!s@$8!s@+G!#7o+!#JL$Q6FO!#ZVyQ!#Ya:5m!u,&HQ!#YG$!tk&I!u,,!s@$L!s@+J!u,,J!u,&IO!#YGW!#4#%!#3wN!#LPx!s|YQ1XQ1Yf:f8f6O3O1g00dkS6K!s8%Q25f:!#gh$6LQ1_!$Lf/<!s?&MO2S6N!xM/S6OQ!#W>+T!$Kb'f>!s-&g!s-%gH!$7W%Q2SO3Q2V!#W@%S6P!#WA,6Q!#4w+_Q10f1O2S6R!#5%C!#=P?5!$iF06S!~w+6S!}WC!|j$1Q10f0!$,7$6T!s6&!#MV$!{J/f0Q6Mf7O!y1%!#:R%S6UQ6LQ6OQ2<f;!ve&V!#m0+<!{>$!#m0&<!#^%&6M!#l~,6WQ2@!sB$!#l~$6XQ1CQ6NQ1EQ6M!#lv&6Y!#lv%=!t4&ZeS6[Q6Z!wf,6P!s/,6Q!#[d$!w5&!w'E!#6D96S!$=xX5!#ki/!sSH!#8P'!#\3/!$%7E!#[A&S6\!x_CS6]!xb$@Q6TQ1@!xk,!$8w+0!$9C-!#3c%?!zh%^!x~/S6_f0f=!#B&$!#4z$qe!#3i:!y;%!#8-%!{w&!wcN!#FT96\!$OD:3O6!vc-!v6E!#9v$S6`!#9y&!$3O&0O2f1O2Q!ur1!#7l$S6af0Q1Ef8Q1Ff:O1O2f8f3O3!|0/O6O6!#4I'!%Bo%Q6K!s3%Q!|M+6VQ6WQ6XQ6YQ!{=%6]Q!w$$>f9!w$,l!w$BQ6`Q!td'9Q1Ff;!td$9f4!td5!#8'-!#73$i2M3H!%8M%Mi2N2H!%=v$Ni2O2HF!s2$Oi2P1q!s1$Pi2Q1p!s1$Q!s+$!$pR$3i2R3FSB!s3$Ro").
Qed.

Section Push.
Variables (Σ : rtsA) (m m' : mem) (k : nat) (j : Z) (usp lo : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hk : (k = 0 \/ k = 2 \/ k = 1)%nat.
#[local] Notation L := (lay Σ).
#[local] Notation FSB := (l_FSB (lay Σ)).
#[local] Notation g := (fs_of Σ k).
#[local] Notation K := (Z.of_nat k).
#[local] Notation pos := ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k)).
#[local] Notation f := (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))).
#[local] Notation g' := (mkFs (fss_hint (fs_of Σ k) + j + 1) (upd (fss_flags (fs_of Σ k)) (Z.to_nat ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))) 1)).
Hypothesis Hj : 0 <= j < NF K.
Hypothesis Hfree : nth (Z.to_nat pos) (fss_flags g) 1 = 0.
Hypothesis Hcr : 1 <= credit Σ.
Hypothesis Hlen : (length (frames Σ) < FRAMES_MAX)%nat.
Hypothesis Hlo : l_ACEIL L <= lo.
Hypothesis Husp : lo + 208 <= usp.
Hypothesis Husp2 : usp <= USTACK_TOP.
Hypothesis MU : munch (sm_W K FSB pos usp) m m'.
Hypothesis WM : wmono asegs m m'.
Hypothesis P_hint : fs_hint FSB K m' (fss_hint g + j + 1).
Hypothesis P_const : fs_const FSB m'.
Hypothesis P_flags : fs_flags FSB K m' (upd (fss_flags g) (Z.to_nat pos) 1).
Hypothesis P_wr : wr_at asegs m' f (fsz K).
Hypothesis P_last : rw_cells asegs m' (f + fsz K - 8) [C8 (Z_to_bv 64 (fl_base FSB K + pos))].
Hypothesis P_sh : wr_at asegs m' (shad f) (fsz K / 8).
Hypothesis P_free : fs_free_frames FSB K m' (upd (fss_flags g) (Z.to_nat pos) 1).

Lemma push_cls : K = 0 \/ K = 2 \/ K = 1.
Proof using Hk. clear - Hk. destruct Hk as [ -> | [ -> | -> ] ]; [left | right; left | right; right]; reflexivity. Qed.

Lemma push_pos : 0 <= pos < NF K.
Proof using Hk. clear - Hk. apply Z.mod_pos_bound. pose proof push_cls as Hc. unfold NF. destruct Hc as [E|[E|E]]; rewrite E; reflexivity. Qed.

Lemma push_flags_ok : flags_ok K (fss_flags g).
Proof.
  pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & _ & HFw & _). destruct HFw as (F0 & F2 & F4 & _).
  destruct Hk as [ -> | [ -> | -> ] ]; [exact (proj1 F0) | exact (proj1 F2) | exact (proj1 F4)].
Qed.

Lemma push_wf : rt_wf (fs_push Σ k g' f).
Proof.
  pose proof (ART_wf Σ m HA) as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
  pose proof W6 as (FW0 & FW2 & FW4 & FWr & FND & FLN & FCNT & FHINT).
  pose proof push_cls as Hc. pose proof push_pos as Hp. pose proof push_flags_ok as (Hfl & Hfl01).
  assert (Hpl : (Z.to_nat pos < length (fss_flags g))%nat) by (apply Nat2Z.inj_lt; rewrite Hfl, Z2Nat.id by lia; lia).

  assert (Hnew : ~ In (f, k) (frames Σ)).
  { intros Hin. destruct (proj1 (Forall_forall _ _) FWr _ Hin) as (_ & p' & Hp' & Hf' & Hb'). cbn [fst snd] in *.
    apply (frame_addr_inj _ _ _ _ Hc) in Hf'. rewrite <- Hf' in Hb'. rewrite (nth_indep_Z _ _ 0 1 Hpl) in Hb'. congruence. }
  assert (Wg' : fs_cls_wf K g').
  { assert (Wg : fs_cls_wf K g) by (destruct Hk as [ -> | [ -> | -> ] ]; assumption).
    destruct Wg as (_ & H1 & H2). split; [split|split]; cbn [fss_flags fss_hint].
    - rewrite upd_length. exact Hfl.
    - apply Forall_upd; [exact Hfl01 | right; reflexivity].
    - pose proof (FHINT k Hk) as X. destruct W7 as (B1 & _). assert (NF K <= 16384) by (unfold NF; destruct Hc as [E|[E|E]]; rewrite E; cbn; lia).
      unfold CREDIT0 in *. lia.
    - rewrite (nbusy_upd0to1 _ _ Hpl Hfree). pose proof (FCNT k Hk) as C. pose proof (filter_len_le (fun fk : Z * nat => Nat.eqb (snd fk) k) (frames Σ)).
      unfold FRAMES_MAX in Hlen. lia. }
  assert (NF8 : NF K <= 16384) by (unfold NF; destruct Hc as [E|[E|E]]; rewrite E; cbn; lia).
  unfold rt_wf. split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|]. split; [exact W5|].
  split; [|split; [|split; [exact W8|split; [exact W9|split; [exact W10 | exact W11]]]]].
  -
    assert (CLS : forall k', (k' = 0 \/ k' = 2 \/ k' = 1)%nat -> fs_cls_wf (Z.of_nat k') (fs_of (fs_push Σ k g' f) k')).
    { intros k' Hk'. rewrite (fs_of_push Σ k g' f k' Hk Hk'). destruct (Nat.eqb_spec k k') as [<-|Hne]; [exact Wg'|].
      destruct Hk' as [ -> | [ -> | -> ] ]; assumption. }
    split; [exact (CLS 0%nat ltac:(lia))|]. split; [exact (CLS 2%nat ltac:(lia))|]. split; [exact (CLS 1%nat ltac:(lia))|].
    split.
    { apply Forall_cons.
      - cbn [fst snd]. split; [exact Hk|]. exists pos. split; [exact Hp|]. split; [reflexivity|].
        rewrite (fs_of_push Σ k g' f k Hk Hk), Nat.eqb_refl. cbn [fss_flags]. apply nth_upd_same. exact Hpl.
      - apply Forall_forall. intros [f2 k2] Hin. destruct (proj1 (Forall_forall _ _) FWr (f2, k2) Hin) as (Hk2 & p2 & Hp2 & Hf2 & Hb2).
        cbn [fst snd] in *. split; [exact Hk2|]. exists p2. split; [exact Hp2|]. split; [exact Hf2|].
        rewrite (fs_of_push Σ k g' f k2 Hk Hk2). destruct (Nat.eqb_spec k k2) as [<-|Hne]; [|exact Hb2].
        cbn [fss_flags]. rewrite nth_upd_other; [exact Hb2|]. intros E.
        assert (p2 = pos) by (apply Z2Nat.inj; lia). subst p2. rewrite (nth_indep_Z _ _ 0 1 Hpl) in Hb2. congruence. }
    split; [apply NoDup_ListNoDup; constructor; [exact Hnew | apply NoDup_ListNoDup; exact FND]|].
    split; [cbn [frames fs_push length]; unfold FRAMES_MAX in Hlen; lia|].
    split.
    + intros k' Hk'. rewrite (fs_of_push Σ k g' f k' Hk Hk'). cbn [frames fs_push]. rewrite filter_cons_class. pose proof (FCNT k' Hk') as C.
      destruct (Nat.eqb_spec k k') as [<-|Hne]; cbn [fss_flags length].
      * rewrite (nbusy_upd0to1 _ _ Hpl Hfree). lia.
      * exact C.
    + intros k' Hk'. rewrite (fs_of_push Σ k g' f k' Hk Hk'). cbn [credit fs_push]. pose proof (FHINT k' Hk') as X.
      destruct (Nat.eqb_spec k k') as [<-|Hne]; cbn [fss_hint]; lia.
  -
    unfold budget_wf in *. destruct W7 as (B1 & B2 & B3 & B4). assert (EP : rt_pot (fs_push Σ k g' f) = rt_pot Σ) by reflexivity.
    unfold pot_ok in *. rewrite EP. change (credit (fs_push Σ k g' f)) with (credit Σ - 1) in *. change (aw (fs_push Σ k g' f)) with (aw Σ) in *. split; [lia|]. split; [exact B2|]. split; [lia | exact B4].
Qed.

Lemma push_bounds : 0 < FSB /\ FSB mod 4096 = 0 /\ SEGTOP_A <= FSB /\ FSB + 0xb09000 <= l_ACEIL L
  /\ SHB <= shad FSB /\ shad (FSB + 0xb09000) <= 2 ^ 44 + SHB /\ (FSB + 0xb09000 <= shad FSB \/ shad (FSB + 0xb09000) <= FSB)
  /\ 2 ^ 44 + SHB <= l_ACEIL L /\ l_ACEIL L + STACK_WIN <= USTACK_TOP.
Proof using HA.
  clear - HA.
  pose proof (fsb_grant Σ m HA) as (G1 & G2 & G3 & G4 & G5). pose proof (rta_sp0_range Σ m HA) as Hr. pose proof (rta_sp0_win Σ m HA) as Hw.
  assert (S0 : SHB <= shad FSB) by (unfold shad; pose proof (Z.div_pos FSB 8 ltac:(lia) ltac:(lia)); lia).
  assert (S1 : shad (FSB + 0xb09000) <= 2 ^ 44 + SHB).
  { unfold shad. assert ((FSB + 0xb09000) / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; unfold l_ACEIL, rtA_sp0, USTACK_TOP, STACK_WIN, SEGTOP_A in *; lia). lia. }
  split; [exact G1|]. split; [exact G2|]. split; [destruct G5 as [G5|G5]; [lia | exact G5]|]. split; [exact G3|].
  split; [exact S0|]. split; [exact S1|].
  split; [destruct G4 as [G4|G4]; [left | right]; unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *; lia|].
  unfold l_ACEIL, rtA_sp0, SHB, USTACK_TOP, STACK_WIN in *. lia.
Qed.

Lemma push_pieces :
  FSB + 8 * K + 8 <= FSB + 0x1000 /\ FSB + 0x1000 <= fl_base FSB K + pos /\ fl_base FSB K + pos + 1 <= FSB + 0x9000
  /\ FSB + 0x9000 <= f /\ f + fsz K <= FSB + 0xb09000
  /\ shad FSB <= shad f /\ shad f + fsz K / 8 <= shad (FSB + 0xb09000)
  /\ l_ACEIL L <= usp - 208.
Proof.
  pose proof push_cls as Hc. pose proof push_pos as Hp. pose proof push_bounds as (B1 & B2 & _).
  pose proof (frame_addr_range FSB K pos Hc Hp) as (R1 & R2). unfold kFakeStackSize in R2. pose proof (flags_range _ Hc) as (F1 & F2).
  pose proof (frame_shad_in FSB K pos B2 Hc Hp) as (S1 & S2). rewrite shad_fsb_end.
  unfold fl_base. destruct Hc as [E|[E|E]]; rewrite E in *; cbn in *; lia.
Qed.

Lemma dw_gen : forall a n, (a + n <= FSB \/ FSB + 0xb09000 <= a) -> (a + n <= shad FSB \/ shad (FSB + 0xb09000) <= a) ->
  (a + n <= l_ACEIL L \/ usp <= a) -> disjoint_from (sm_W K FSB pos usp) a n.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#%2ap%1p%2p%3p%4p'2g0000S10Q10g003NS11g004CS12g007=S13f1f0O2g00gfg00i3S14p,2ΣO1O1S15O2Q12Q13Q15g001HS16g001fS17Q!s%Cg009@S18!s7'8!sF18!s8%g002KS19!t?%:O1S1;O1!s$KS1<O2S1=f1O2O2Q11!t}%f2f1!uL$;kS1>Q15O1S1?!uC&>Q1=O1S1@f2!s[13f2!s[$j>Q!u|0A!s_$p,3uspf3O!sK%kMg003hS1B!v@'!vC&9eS1CQ16!ua-!uS&DO1S1EO1S1Fg00lkS1Gp,1kO!u2$S1HQ1FO2S1I!sq%!si1!s%5!so$J!v17KO2S1LO2S1MQ!tm&LQ13g00mK!t#$!tE+S1Ng000hS1O!sG%n[g00ok!us$!sK$2O1S1Pp,1jO2S1Qg005;!sg,1S1RO2S1SO2S1TO2S1UQ!v/,T!u9$9!t7%V!uLI!s%+8Q1D!t0%WO!xi8O1S1XO2S1YO2S1Z!tF'Yg00=5!u]/Q1SO3S1[O2S1\!tm-[g00:_!uC0]O2S1^Q1=O2S1_!sR'?!yJ$[O1S1`O2S1a!sk-`g008cS1bQ1]!x-&cO2S1dQ1@O2S1e!sO$Ag0118S1f!y[%!u{48!s+'!y@&gO1S1h!u`/iO2S!wJ%kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2!tl$MQ1qg011US1rg012i!v,-5Q1S!tW%O4S1sf6f5O3f0!s[%!sd$UQ1pQ1rQ1sf:f9!sC%!s:%BQ1ZQ1o!sC&>f=!sC%!s:%BQ1\Q1n!sC&BfA!sC%!s:%BQ1_Q1m!sC&FfE!sC%!s:%BQ1aQ1l!sC&JfI!sC%!s:%BQ1eQ1k!sC&NfM!sC%eQ1kg0146Q11g000NS1tQ10!u_+g0030S1uO3S1v!~D$!sE0!wK'!w9&wO3S1x!sJ79O1O3S1yO2S1zO2S1{g015QS1|!#3A+RfQO2S1}Q1H!#3l%IfR!#3d$B!sL'}Q1T!sC&V!sC%S1~!sF1[!sF&^!sF&20!sF1`!sF&d!sF'1!sF1j!#4X-!sI&2g015lS23O2S24O2S25O2S26O2g016HS27g016oS28g017Gg017gS29Q10g018GS2:!sP$8f!#5h&2S2;g01:4S2<O2g004_S2=Q1GQ2;O1S2>!s1$<!sP%?g01;FS2@Q2:Q10Q28!sD$=g01;kQ2;Q2>g00B[S2A!sE$>O2Q2<!sh'Q!s<%!sv+O<p,4HlenO4S2BQ2?Q27!xH&2:p,1kg00I1S2CO3S2D!s@3HRS2EQ2EQ2C!xb$2FO3S2G!sJ,!sB+3S2HO2S2IO2Q!x]$<MS2JQ2DQ2IQ1vQ1zQ!uH+!sd$O1Q1!so$10O1Q2:Q2:g01=5!yf+f1!sI$f0O1O3!sZ%f1f0O3g01=R!#<t$O3i201ypB0120i211x!s1$1S2K!tl$!zT+!v4'!#7m'2LQ2CQ1u!s@'uO2O<Q2JQ2GQ2HQ1xQ1y!u$A!t03LQ2FQ1w!sw'w!sw%!shR!vl%!|S'!sr'!#8b&O<O6O6p,2HkO4S2M!w0%>5S2N!}4'2Q1u!u^0OQ2N!y}&P!sE&2>O2S2Q!s?$<!s[-!zA+Rg00@!#7F+2S!sI']!|\&u!s?$!s1'cO2pB1000!s+%S2Tg00@1Q1QQ1RO2S2U!sP'Q!s[,R!s1,SO2S2V!si1Wg00ASS2X!tT,Yg006FS2Z!y9'FQ1uO3O!#4U']Q13Q1C!s?$cO2Q1O!sc,[O2O3!t''\g00B4S2]!sF%Q2Ag00C5g00C[O2Q2=!uX'eO3S2^!#:[&uQ2!sE&2[!sE$O2S2_g00DAS2`g00D]S2a!tB,beS2cQ2bQ2X!v&,dQ!u7,R!u7$S2e!u:,Q!u:'RQ1b!s\,fO2!vF$!u:,gQ2]!sF,h!u''!vu$BQ2V!s7$S!s7$!we'S2ig01>Z!s],j!sL$!tU$!s]%!s4%S!wb&S!s?$S2k!sh,lg01?A!sh,mQ2e!u2&2f!uE$!sP'ng01?g!sP,o!sP,1SQ1Q!sP,pQ2`Q2a!sQ,qeS2rQ2qp-0p-0!sX$!s%0g00F1S2sg00FQS2tg00IPS2ug00J<S2v!sI%_IS2w!s1%`2!yG%O2S2xg00GiS2y!u&$!#54$FO1S2zO1S2{O2S2|O3Q!sl$Q!sL&!s_$}!s4'CO2S2~O3S30O3g00JeS31O2S32Q2sQ2tQ2u!se'|g00f>S33!tV%fgS34!s1%gHS35!#Cr&36!t&'zO2S37O3O3Q!sz%8!sz&!s/,!t44!t+$Q!t#$Q35Q1E!sz%9Q37!u?,!u4+!#7W%2S3:O3S3;!t8+<!u44w!s+$x!sn%30!sP+=!tYC9Q!vb$!t'->!sY'!t4'!sk+!sb36!sb&7!sb+?!sY3!s/,>!tX3!t7>!s/,<!seF!s\5?!snO!sJ5!sA+!x@=!sJH!uN5!urG!vbcg00KQS3@Q2tO1O3!s$~!s$2g00L1S3A!tG$g00LQS3B!y?$!s+3g00LoS3CQ10f6O2S3Df6g00MMS3EQ10O1O4f4Q!s2,2Q!sR%5O2S3FO4f1!s7&3O2O4g00MkS3G!sT$g00NIS3Hg00NmS3I!s;'OXS3Jg00P7S3KQ3Kg00PWS3LQ3HQ!sL&Q3JQ!sB$Q3Lg00Q[S3M!sB:R?S3N!u?%U6S3OQ10Q1gO2S3Pg00`[S3Qg00RjS3R!sA$uO2S3S!ty$T4S3TO7S3Ug00TTS3VQ3K!tq$V_S3W!t?7Q!tV9Q!tQ$Q3PQ3QQ!tR&JO2S3XO4Q3TO7g00WjS3Y!sc7f8O6S3ZO7O8Q!tQ&!v%:!s=<!tc@S!tc$P!tX&S3[!t4,!uZ:!tu99O6S3\!t;BX!t;0!uJFg00XNS3]!uOV!w-%DO2S3^g00SMS3_Q3S!tJ&Q!szX^Q3_Q!yA&wO2S3`!su+!s^L!#W4'3a!u~,7S3b!xMD!sHE!uJUg00UYS3c!vQ-9O2S3d!s4'!#QS%2O3S3eg00WCS3f!sC'8!uB+g!yW+h!v&B!t9%g!v,'<O2S3iO3Q3fQ3d!v0+!ua,!wnWe!st$!t8&g00V<!s1$!t@%FO2S3jQ3^O3O3S3k!x1I!ss%kQ3j!tz4O8!s$'g00Y2!sl,LO2S3lg00YTf0f2!#G;$ZFS3mg00ZfS3nO2Q1tQ!s6$[Ff0f2O2Q3nO3dg00\!#B@$uf1O3O4S3oi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__p!sz%;i2<4__p!sz%<!#E1:Q2=f4!#6Y%p!#G9$f5!#9E$qf7!#G-&!#H<$!#90$rQ1Bf9Q2=f7f6!#H;+!#Y5'f5!#I\$3s!s90w!#R3$!s3%!#Y&&!#e4'!s?$6!s_$!s60!s\,6!s\62Q13f4!te%tf6!#I<%3f6!zx$f4!sO1!uM&uQ13f7!#MN$f8O2O2S3v!sa'Q3v!zB$f5!uP,!s+>125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0Q2VQ2k!#Km$!#_T-fbfcf4f5f?fAfaO=i2=7__arith!yD$=!u;,bfaO2S3w!#\5-bO2O2ei2>3H10!sW$>i2?2H9!s2$?i2@2H8!s2$@i2A2H7!s2$Ai2B2H6!s2$Bi2C2H5!s2$Ci2D2H4!s2$Di2E2H!sz%Ei2F1H!s1$Fi2G6__sat!t1%Gi2H7!s6$!tN&Hi2I5cstr1!s5$Ii2J!s5$!sD%Ji2K4cstr!s4$Ki2L3Hk!sA%Li2M5Hlen!s5%MQ1|Q1~Q26Q!#Zk%MQ1{Q!#UU'2OQ2PQ!#U1,2RQ2SQ2TQ2UQ2WQ2dQ2gQ2hQ2iQ2jQ2lQ2mQ2nQ2oQ2pQ2rQ2qQ2YQ2\Q2^Q2_Q2cQ2b!|9=sQ!#I6/7!#Ig-x!sE32|!#Ja-y!#E0&!s/+x!s/4yQ!#EF/S3z!s/%Q!#D<%!#D10CQ10f4O2S3{f2Q!#CW&!sH/!#D$$f6Q3DO4f3!#D9+O4Q!#Co%!#@<RU!#?gC!#BCE^!#7{'!#Ap_!#ACD\!#>8D!#A$P!#9}G!#<2'^O3S3|Q3aO3S3}!#;<,!#=6$hO2S3~!#;?&XO2O3S40!v:+!tWe!t&+KO2!#;^%|!t,K!#=o\~!#=IN~Q3iO3S41!#=L1S42!#?Kf|!tZI}!#>r;Q3lQ3opB2122!s+$3!s+$!#<{$!#<s$!#<k$7!#=5$!#=,$!#<}$!#<u$!#<mA!#<c,4O2!#<`,!#<V&3q!#<P+!#:@$t!#E}+!#:i%X!#;/$!s5$8!x]$Q3u!#;A'3tf9!sE+9!#C[$43!#;d/!#;[%f8O2S44!#;S'44!t9,!#;X~Q15!#_n$Q1Nfbfcf7f8fSfWfaO=!w6$!#;G&3w!#p0-!#;>$!sG$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#:r$I!s+$J!s+$K!s+$L!s+$MQ1|Q20Q25!#9y~!#9yJ!#:#7!#`i/{O1S45O1S46O2S47!#\U,!sM$45O2S48O!#_X'49!#:0;!sA6y!sA=x!#;%;!#^1447O3Q48!tR+:!s}':!tR4:!t7F!#<C<!sw>!t$6!sn>9!sJ<!v_G!w'~!w''!vbA!#?2&!s$~!s$$!#@:8!#@F37O2S4;f8Q!#]A;!sY48O2!sV05!#@^-!#A198!#A1~!#A1V!#>8$WO2S4<!#TC&4=!#ZU::O6S4>!#AZ~!tH;;O6!uFA4<!#]104?!tuH!#=aVXQ!#[bd!sj%!#[WI!sS%!#[G/4@!uQC!sHE!tCA|Q3fQ41!#D,f40Q3fQ!#[<'!u0D!#BIDh!u3G!#CE/A!#Az+!#A~bi2N4__x!s@%Ni2O4__x!sH%O!#BBG!#BH38O2f9!#BH1;Q2=f9!#Wx88!#W?18!#W?-8!#W?0S4B!sO,9!s_29!s_/9!#Wx2!#Wb$!#5r$CQ43!s:+:Q1X!#DK$!#A>%4Cf;!sD+;!#X<$6!#CV,44!#Cy-f:O2S4Df7!#CHG!#CTTN!s+$O!#C`8S!$8e0RQ1]Q1[!#Cl'?fAfKfOfaO!#C7$!#Cp-!$4Z+!#Cp~!#Cp11Q24!#CpY!#CL2!#D&F!zp?!s%+!#=\$!#Cv746O1S4!#{H$4F!#Cs3EO2S4GO!#Cs+H!#>Q&!s/=!t6+48!#Wq,:!sk-I!sP47!sP,2~!sP-J!t==!sk'!sJ+!#DT5FO3Q4G!st+K!sY'!s/P!t74!s/,I!swXK!sn=!u]5!sJG!s/Y!uN5!sJG!vb~!vb~!vbW!tp~!tpc!$#>~!$#>9!s$k!#IWI9O2f;!#ITM:!sV26Q4;!#IO0Ff3!#IT1;!sh0;!#J>0!s$%!#IcZ!#IAB!#Eg/!#As&!#GVB_!#a608Q1;O1O2!s6':O2S4LO3!#A|&!#Ik[!#KpC4=!t{Ef!uX,!#KG~!#KG:=O6Q!#JrH!#Hi~!#Hi,!w{,8!$SN,4M!#<h$N!#I-f!#}k'!s|'O!#I>O!#dV\4O!#M/G4N!#~F;!t`:!#S/VS!t`$L!t`IL!#l01!t`+!#KG2!#fKgN!#K;$i2P4__x!s@%Pi2Q5__x10!s5$Qi2R!s5$!#|t$R!#Kg%!#ClF3s!#J7%:Q13f;f5!$F=+Q2=!#{d$!$EL%f7!#Iv%f;!$NI$!#}>07!sN$f>Q2=f<!#{&$!#LA2;!#K`1;!#K`-;!#}8:<!s\2<!s\/<!#L>444f<!tv%!tU$!#Kd+=!s<%>!#KZ$!$JO'!sT$!u'$=!#L<-D!#L\-f<!#N|$!#L9Q!#LE`P!s+$Q!s+$R!#LW$!#LQ$1P!#LQ0@Q1?Q1Rp,1jQ1cQ1`fbfcf2!#}t'CfGf`p,2HjO!#Kf$!#L_-!$Ys+!#L_~!#L_12Q23!#L_~!#L_4!{t<!#AV$!#cs5!s/~!s/~!s/G!#D8_!#BjC4;!#dU-f7!#Bc6!#B'%7Q3D!#BO0{!#dfh!#7fE!#B%4W!sr\!$BU&Q3\!$B5~Q!#:A-!#BLA>!#bND!su-!#dvz4O!#dvd!sj&!#dvH!sS&!#dv0P!#C3CP!#AzfEO2S4QQ3fg01@M!s?$!$?{'i!$&H$R!#B5~!#B5$Q!vFH3g!#B5/S4SO!$AXf!uW,4S!$$a-!#A>k!#eME2=f3!#@E-4f7O2f8!#@=14!#@=$:Q2=f8!$#N-!#?O+7!#?_17!#?_-7!#?_14BQ12f8Q1ff6!x]%!$$v+!#dF%f7!t6%!#d~'Q1ff8!sS+2f8!#g0-!#?7o!#dP?AQ1R!$pk%!$=j-Bf_O!#>@$!#>m-!$qB/!#>p~!#>p,2`!#Sa&O4Q1rQ2sQ29!x\%O2S4Tg01A0S4U!xr'HQ1IO4Q2sQ4TQ!s=,TQ1V!s=6[Q1^!s=6`Q1d!s=6j!$yY&Q3@Q4T!#<4-fRfQO3e!$ww%!s3%i2S2Hc!u>$Si2T2P!{?%Ti2U2P!{Q%U!$p5$n21010!s#$12!s/&!sF$Fi2V2P!|'%V!sR'01!sR;W2P!|]%W!s~+!sR<X2P!}7%X!sREY2P!$IS$Y!sREZ2P!$I9$Z!sRE[2P!#K}$[!sR?!$CG$\2H!tR%\i2]2H!t2%]i2^2H!sj%^i2_1n!s1$_i2`1a!s1$`o").
Qed.

Lemma dw_hint : forall c, (c = 0 \/ c = 2 \/ c = 1) -> c <> K -> disjoint_from (sm_W K FSB pos usp) (FSB + 8 * c) 8.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#&,mp%1p%2p%3p%4p%5p'2g0000S10g003NS11g000NS12Q10f!s;$0S13O3Q11Q!s;,1HS14g001fS15g002KS16O1O1S17O3!sO'Q14Q!s=$3O2O2g006FS18!sD&1g00lkS19p,1k!sJ$1g00kMg003hS1:g004CS1;g007=S1<Q1<g00gfg00i3S1=p,2Σ!tA%>g009eS1?!t?$5!s%'!t_&@O1S1AO1S1BQ!t<+2O2S1CQ1BO2S1DQ1<Q1>!sd1!s%5AO1!s$5S1EO2S1FO2S1GQ1:Q1;Q1F!t{%mK!s|$!tB+S1Hg000hS1I!sG%n[g00ok!uA$!sK$2O1S1Jp,1jO2S1Kg005;!sg,1S1LO2S1MO2S1NO2S1O!t@'<Q1N!w5+2S1P!uII!s%&g009@S1QQ!vK%RO1S1S!ud7!tS%TO2S1UO2S1V!tN'Ug00=5!ue/Q1MO3S1WO2S1X!tu-Wg00:_!uK0YO2S1Z!u$PQ1Q!s/4!s5+!s8%!xm&[!u+'\!uG;!s$1S1]O2S1^O2S1_!u-%g00;kS1`Q1>O1S1aQ1`Q1WO1S1bO2S1c!uT-bg008cS1dQ1Y!yt&eO2S1f!sZ$^O1S1gO2S1h!s}%j>Q!{00ig0118S1jp,3usp!v'4Q!s+'!uS&kO1S1lO1S1m!u6,nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2S1vO2!u0$GQ1vg011US1wg012i!x2->Q1M!tZ%O4S1x!wj'?Q1Bf4O2O2Q1BO3f0!sl%!su$OQ1uQ1wQ!sT28O2S1y!sW-!sN%:Q1VQ1t!sW6<!t,0!sK%:Q1XQ1s!sT6@!sT0!sK%:Q1_Q1r!sT6D!sT0!sK%:Q1cQ1q!sT6H!sT0!sK%:Q1hQ1p!sT6L!sT0hQ1pg0146!#6?'!v|-3O3S1z!s@77O3S1{!s=4!#6N&S1|O2S1}O2S1~g01APQ!#60$_S20Q13Q1>O2S21!tv$!sj%I!tp$EO2S22!tH%23!{E'1Bn!sX&4!{2'^Q1iO2S25!{i+7ZS26Q1aO2S27!sM'g!#4w$:BQ17!tm$\O1S28O2S29Q26O2S2:O2S2;!sW$1!t%'aO2!se'>O2O2S2<!sx&2:!tG&=!|a'ig01D>O2g01EOO2S2!tw$?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2E!{A%21Q2E!wi6R!wi/!sK&:Q23Q2D!sT6V!sT0!sK%:Q24Q2C!sT6Z!sT0!sK%:Q25Q2B!sT6^!sT0!sK%:Q27Q2A!sT6b!sT0!sK%:Q2;Q2@!sT6f!sT0!sK%:Q2<Q2?!sT6j!sT0!sK%:Q2=Q2>!sT6n!sT0=Q2>g015QS2F!xT'<!sV0q!xT%G!#5j$2HQ1C!xq&DQ2G!ss%!y7'2HQ1N!sD&P!sD&S2I!sG1W!sG&Z!sG+J!sG1b!sG&f!sG+K!sG1o!sG$!#6g%!sJ'Lg015lS2MO2S2NO2S2!z1$P!z=$6HS2Qg016oS2Rg017Gg017gS2SQ10g018GS2T!sP$8f!#7{&2S2Ug01:4S2VO2Q20Q19Q2UO1S2W!s1$V!sK%Xg01;FS2YQ2TQ10Q2R!sD$0g01;kQ2UQ2Wg00B[S2Z!sE$WO2Q2V!sh'Q!s<%!sv+O<p,4HlenO4S2[Q2XQ2Q!#3m%2Tp,1kg00I1S2\O3S2]!s@3HRS2^Q2^Q2\O1O1S2_O3S2`!sJ,!sB+3S2!~n$!w3$~g01<MS2cQ2]Q2bQ1zQ1}Q!uH+!sd$O1Q19!#4A$O1Q2TQ2Tg01=5!#5@'f1!sI$f0O1!#Dw$2Tf1f0O3g01=R!s1$2O3i201ypB0120i211x!s1$1S2d!tl$!#6-'!v4'!#B_'2eQ2\Q13!s@'3O2O<Q2cQ2`Q2aQ1{Q1|!u$A!t03eQ2_Q17!sw'7!sw%!shR!vl%!#8,&!sr'!#CT&O<O6O6p,2HkO4S2f!w0%>5S2g!#8f&;Q13!u^0hQ2g!y}&i!sE&2WO2S2j!s?$V!s[-!zA+kg00@1S2l!#8x+m!sL'>!|\&3!s?$!sx'!|A$npB1000!s+%S2og01Fa!v1$8O2S2pQ!#:0%7!s^,8!{p&3Q29O2!sf1q!t6'7O2S2rQ2Mg01GI!sw%f1O3pB0000i222Ha!xf$2S2sQ!sP$!t-'!s{/!sF$tg00@b!#Br'2u!t3'Y!uN,B!s1,e!tc3vQ2lQ1KQ1LO2S2w!sN'K!sY,L!s1,MO2S2x!sg1yg00ASS2z!tR,{Q!#Lz&Q1BQ13O3O!#>F'YQ1<!#68$!t[$Q1I!s^,|O2O3!s~'}g00B4S2~!sF%Q2Zg00C5g00C[O2S30!wD'BO2eO3S31!#=P&3Q2|!wM%2|!sE$O2S32g00DAS33g00D]S34!tE+35eS36Q35Q2z!v$+37!u:-L!#?<$38!u=,K!u='LQ1d!s\,9O2!vD$!u=+3:Q2~!sF,;!u''!vs$:Q2x!s7$M!s7$!wa'S3<g01>Z!s],=!sL$!tU$!s]%!s4%M!w`&M!s?$S3>!sh,?g01?A!sh,@Q3!uE'39!uE$!sP'Ag01?g!sP,B!sP,1MQ1K!sP,CQ33Q34!sQ,DeS3EQ3D!vW$!|g&3F!vW-E!xk2>!vT'E!vT$!sY%O2!|}$!t6,G!vQ$>Q1EQ!xT,E!xT&H!uv$n!xL$2!sf&S3I!ti'!tT'JeS3KQ3Jp-0p-0!tK$!s%,g00F1S3Lg00FQS3Mg00G=S3Ng00GiS3OQ10Q2\O2S3Pg00IPS3Qg00J<S3R!v_$PQ!s/&!sP%^!s%'_O1S3SO1S3TO1S3UO2S3Vg00f>S3W!tF%fgS3X!s1%gHS3Y!#R5&3Z!st&3SO2S3[O3O3O3g00JeS3\!u[%]Q3LQ3MQ!s/,Q!tW'W!s+$!sj+TO2S3^O3S3_!sH'[!t|'_O2S3`O3S3aO3Q3!u]$b!sw4^!s^-!t'+`O!{m$c!s^+d!s^'!s/5Q!vB33UO1S3eO2S3fQ3_!sj+g!sX'!s/>!ss+fQ!tL-h!sE'h!siF!t+G!u_+fO3S3iQ3^!t:+j!sS'j!s\4iQ!vh-k!sN4d!tt4!x,+b!s/4N!yj-\!y/%l!t9-P!tx4VO3Q!yD%Q!y='m!tH4d!v+O!s/5b!s/=m!s/4!t:+!vP5NQ!uCB!yA+eO1S3nO2S3o!uV5p!sv'k!s/4!w;5!s/+!s\>!|f5!sJ5p!t$=j!s\F!v'5!se+!va5!w6>!x/Yd!tC=!t15!u{+h!s\4!u`5!uN5!tpY!~%Y!#4,=!uE5!s/>b!swF!u<}!s/5!vt5!#3]a!~q~!~qa!~&ug00KQS3qQ3MO1!#<4$!s$~!s$~!s$~!s$Pg00L1S3r!vo$g00LQS3s!#@P$LoS3tQ10f2O2f1Q!s=$Q!sC'MMS3uQ10O1f4Q!sM%5O2S3vO4f3Q!sA&O4O4g00MkS3w!s7$g00NIS3xg00NmS3y!s;'OXS3zg00P7S3{Q3{g00PWS3|Q3xQ!sL&Q3zQ!sB$Q3|g00Q[S3}!sB:R?S3~!tu%U6S4!#DE$[O2S41g00`[S42g00RjS43!sA$3O2S4!ty%T4S45O7S46g00TTS47Q3{!tq$V_S48!t?7Q!tV9Q!tQ$Q41Q42Q!tR&lO2S49O4Q!t2%:g00WjS4;!sf7f7O6S4<O7O8Q!tT&!v+:!s=<!tf@4!tf$1!t[+=!t4+!u]:!tu:8O6S4>!t;B9!t;2?!uMFg00XNS4@!uRV!w4%!#n+%2S4Ag00SMS4BQ44!tR&Q!t#XAQ4BQ!yL&7O2S4C!su'!s^M!#uB'4D!sc&O7O7S4E!xUD!x>F!up%6O2S4F!w4+G!t$C!tJDg00Q7S4H!wR\5!uk+I!v%$A!uq'6!tjD!wnW!t3%!xZa!sj%!xOJ!sS%!x?1J!|`,!tNUg00UYS4K!t+$!s+%Fg00V<S4L!s4$!yc%BO2S4MQ4IO3O3S4NQ4MO3S4Og00WCS4P!sb+Q!s]&MQ4A!sR%Q!uPI!sf%Q!t#$Q4PQ4N!u[,8!s$/g00Y2!sp,|O2S4Rg00YTf0f2!#[#$ZFS4Sg00ZfS4TO2Q12Q!s6$[Ff0f2O2Q4TO3dg00\!#VP$3f1O3O4S4Ui234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:i2;4__p!sl%;i2<4__p!sl%<!#Vy7Q20f3!#9G%V!#Zi$f4f5O2f6!#Z['4W!#XC$f4O2S4XQ1:f8Q20f6f5!#[k,4Y!$-7+4Q!$-G04Q!$-',4!$-'0!t&&!tP$Z!sY,6!si26!si/6!si1S4[!s?'f7O3g00\QS4\!tg%!si,7!sy27!sy/7!td2!#pj,f7Q1yO2S4]!#cA%!s8$?Q1Bf9!tM%^!#^7%<Q4^!sJ%4]!v9,!s+J126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0Q2xQ3>!#`4$!#hY'p+01IQ1>f7f8fEfdfhp+01Gp+01HO>i2=7__arith!z,$=!#sB7!sS%!uH$_!}`&`!#sE-4_O2O2ei2>3H10!so$>i2?2H9!s2$?i2@2H8!s2$@i2A2H7!s2$Ai2B2H6!s2$Bi2C2H5!s2$Ci2D2H4!s2$Di2E2H3!s2$Ei2F2H2!s2$Fi2G2H1!s2$Gi2H2H!tF%Hi2I1H!s1$Ii2J7__sat!tb&Ji2K!s7&!s_%Ki2L!s7&!s|%Li2M!s7&!tA%Mi2N!s7&!t^%Ni2O5cstr!sh%Oi2P!s5$!t0%Pi2Q4cstr!s4$Qi2R3Hk!sA%Ri2S5Hlen!s5%SQ2FQ2IQ2PQ!#r|%fQ1~Q!#mf'2hQ2iQ!#mB,2kQ2mQ2oQ2pQ2qQ2sQ2tQ2uQ2vQ2wQ2yQ37Q3:Q3;Q3<Q3=Q3?Q3@Q3AQ3BQ3CQ!#d-%{Q2}Q31Q32Q!#gq$3FQ3GQ3HQ3IQ!#bg,!~o6!#L#%!#Xe'`!s/%g00_IS4a!s1%`!#5D$!y9$bQ3lO3Q3P!#7L$c!#\h$4!#M4&!s/f!#MS:S4eQ!#J#%!#Ic-!#IT%4O2S4ff2Q3vO4f1!s<&3O2O4Q!#IT%!#Evo!v_%kO2S4gQ42!#=d+S4h!#F%B!t$Ag!#A`,@O2S4i!#>f'!#H=~42Q4g!u:+j!#H=C!#GzBi!sx0!u/G!#D7D!#>IFF!#?b&EO2!#>Q%!s?%AQ4iO3S4k!vm+!t]B!#AW_Q4O!tJ$!t<,!#Kf89O6S4l!#@;-Q4RQ4UpB212!#4]$!#4R$!#>2$6!#>b$!#>Z$!#>R$!#>J$!#>B$!#>:$i2T4__p!#?$$T!~Z<2!#=Q%!#r3%f5f4!#>H-!#=A%5O2S4m!#>E'5f6!#;2+!sI&2O2S4n!#9X$f!#zh&<!sQ'!#<q+5!#tx$4o!s90!#=++5!#>#2p!#=//5!#<u%!s|&BO2S4qQ1<f7f8O2O2f<!#<rE!#<fI!s+$Tf0!tL$P!#;}2I!tm%rO2!#=4&LQ1MQ1H!#=-':f;fdf~!#<R$=!x/$!#<t&4`!$0U-!#<T%!sH$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#;d%!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#:[$JQ2O!#:[~!#:[n!#8_:!#[?%2Q4f!#8Z$!s=03!s625Q3vO4O4!#8w[!#8?nQ!s%'6!$Df%2S4s!#7<'t!#8Q`!#7|es!#8v1u!#8#~!#8#9T!#8#'A!#7q~!#7q3!t<'S4vQ!#7Yr!#7QA4WQ4YQ!#6b-TO2f5O2Q!#5z'4qf7!#5Z}ZQ!#5E-!#KS$W!#5E1v!#5E:!$>S+!#5E~!#5EVKQ2N!#5Ej!#4y5!#5WE!#5E6!xm3!s%5!#I-2!$+:03nO1S4wO1O1S4xO2S4y!sO'o!#{>0X!s+$Y!$Y;$2!$#Z%P!#H?$!#IQ%z!#Hj&z!tD4!#|&04wO2S4{O3S4|!sH'V!sy$S4}!su+~!sl34{!sS-_!tG,50!tG3!s/>!v$54xO1S51O2S52Q4|!s|+3!sX&!s/+!t,G!s\G!uG,!w3+f!s8'a!s+$b!v~&l!v~/54!t%'!s/~!s/`!xpG52O3S55Q4{!uN+6!sn'6!sn<!s/6!y54!$4U2^Q5!$[\+2!$-|,57!t6N!x6+!t6+55Q!zd,58!s`=4!s/~!s/~!s/~!s/T!xf>!x4Q!yz+8!s\~!s\&8!se3!s\}!s/,~!t$=4!s/~!s/~!s/~!s/T!wv?!#8mN!wvG!t:6!#5xE!vP~!vPX!s/5!u&6!#<Q{!s\6!#>c'!w@O!#3t+!#?JN!uN}!xB~!xBX!s/5!u&6!#=v`!sSH!vb5!#=-~!#=-~!#=-~!#=-~!#=-'!wvQ!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-e!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&J!$Qc~!$Qc~!$Qc~!$QcX!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$?!#}X7!$7/$!$7J39O2f;!s2&;O2O4f6!$Z%-f!#~E85!sX&7!sX$3!s~6:!s~%!sp'!t2+8O2!#~W_!#~5C!$O'/!#za&!#|nBB!#{W&!#rj$mO2Q41O3!$6#&!#~[[!$$TC4t!tkEP!uH,!$$7~!$5d:=O6Q!$#zI!#~FV9!$S~e9!$S~N9!$S~459!uQx!$&B1]O2O3S5:!x@$!z#%SO2S5;!u-I!sX%QQ1RO1O2S5<!sn$!$ZQ&!$'7E!$+`C!u}E!tpAkQ4PQ5<!$+oI!sr@5;!$,cP!$\UV!$Yw$!$e2&!$\EEJ!sHD!$3qV4!u`$1!xsI1!$CH1!$0RB4v!wzG!$Z?;!$0]bi2U4__x!sF%Ui2V4__x!sN%Vi2W4__x!sV%Wi2X4__x!s^%Xi2Y5__x10!s5$Yi2Z!s5$!$YL$Z!$1[%!$'ZF4o!$@V%8Q1<f;f5!%2u+Q2!$X2%!$BJ&7f9O2Q1;f9!%@{$!$B/07!sN$f>Q20f:!$@k$!sF&!$Ao'9!$X,19!$B#-9!$X,9f4!~x$f<!tJ%=!%V%%4m!sn,<!s~2<!s~/<!s~3!s{$9f:O2f@!sz%@f:O2!sU&:f?O3Q!$Z94;!t22;!t2/;!t23!%;]%f?O2Q20f?!%VQ&!$DH,!%=&%f=O2O2S5=Q1BO2f!%AR&<f>!sc$5=O!$ZDR!$6F`U!s+$V!s+$W!s+$X!s+$Y!s+$Z!$6j$!$[$$1JQ1gQ1aQ1M!%VU,Lp,1jQ1eQ1b!$6i'5!$[:%Lfdfhfjfn!$[@+p,2HjO!$5q$!$6}-!%N1+!$6}~!$6}VLQ2M!$6}~!$6}X!$<r81!$6t4^Q4!%7w'5>!#Su&!s/e!#TA:!$Fm8!s+%v!#Gs-f2!s2-!#G}8!${]&6!#G}&!#HW+!$G-Z6!#C|C:Q4>!#E-^!$xTDlQ!$wdG!#>PA!#An-AO2S5?!#>[J!$Fi`5?Q4Pg01@MQ1!$WY$!#CU$n!#CU$@!tTK!$Fnf!t<-!#H{8:O6!#=Z0!$G,]U!#<V%B!$G3E10Q!$n|,6O2f7!#;f'!$no$9!#<Q$!$no,!#8W%2!#;F$6O2Q4ZQ1;f8Q1jf6!w#%2Q4[!#9M/6!#9M%7O!$Vo&Q1jf8!sT&f>!#9CK!#8wH!$HE4!%^C%!$HH1iQ1L!s@%!$lu/Xfdfi!$HP$!#7{$!#8Q-!%_;/!#8T~!#8TR33!#TQ$O4O4Q1wQ3LQ2S!xT%O2S5Ag01A0S5B!xj'CQ1DO4Q3LQ5AQ!s=,NQ1P!s=6WQ1Z!s=6bQ1f!s=6o!%p`&Q3qQ5A!#7$-Q!%dQ$3e!%eJ%!s5'i2[2B!{/%[i2\2B!{A%\!%^O$n20010!s#$12!s/&!sF$Ii2]2B!{s%]!sR'1!sR<^2B!|M%^!sR+1!sR;_2B!}#%_!tR+!sR<`2B!$yO$`!sREa2B!$b/$a!sREb2B!$y}$b!sREc2B!#H9$c!sR?!$rX$d2Hc!s2$di2e2P!w2%ei2f2P!vj%f!vjEg2P!vj%g!tjEh2P!vj%h!w>Ei2P!vj%i!sREj2P!vj%j!sREk2P!vj%k!sREl2P!vj%l!sR?!vj%m3Hne!sS$mi2n3Hc'!s3$ni2o1c!s1$oo").
Qed.

Lemma dw_flags : forall c, (c = 0 \/ c = 2 \/ c = 1) -> c <> K -> disjoint_from (sm_W K FSB pos usp) (fl_base FSB c) (NF c).
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#'P?p%1p%2p%3p%4p%5p'2g0000S10g003NS11g000NS12Q10f!s;$0S13O3Q11Q!s;,1HS14g001fS15g002KS16O1O1S17O3!sO'Q14Q!s=$3O2O2g006FS18!sD&1g00lkS19p,1k!sJ$1g00kMg003hS1:g004CS1;g007=S1<Q1<g00gfg00i3S1=p,2Σ!tA%>g009eS1?!t?$5!s%'!t_&@O1S1AO1S1BQ!t<+2O2S1CQ1BO2S1DQ1<Q1>!sd1!s%5!sj$EO1!s$3S1FO2S1GO2S1HQ1:Q1;Q1G!t~%mKS1I!t&$!tH+g000hS1J!sG%n[g00ok!uD$!sH$2O1S1Kp,1jO2S1Lg005;S1M!sg,1S1NO2S1OO2S1PO2S1Q!tC'<Q1P!w;+2S1R!uOI!s%&g009@S1SQ!vQ%T!u`5!uh,UO2S1VO2S1W!tK'Vg00=5!ub/Q1OO3S1XO2S1Y!tr-Xg00:_!uH0ZO2S1[!t}PQ1S!s/4!s5+!s8%!xp&\!u+']!uI=!s$/S1^O2S1_O2S1`!u-%g00;kS1aQ1>O1S1bQ1aQ1XO1S1cO2S1d!uT-cg008cS1eQ1Z!yw&fO2S1g!sZ$_O1S1hO2S1i!s}%j>Q!{30jg0118S1kp,3usp!v'4S!s+'!uS&l!u01mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2!u&$HQ1ug011US1vg012i!x+->Q1O!tT%O4S1wQ!{0$f4O2Q1Mf4O1O3f0!sh%!sq$QQ1tQ1vQ!sP+8!sP%8!sP'!sG%:Q1WQ1s!sP0<!sP%<!sP'!sG%:Q1YQ1r!sP0@!sP%@!sP'!sG%:Q1`Q1q!sP0D!sP%D!sP'!sG%:Q1dQ1p!sP0H!sP%H!sP'!sG%:Q1iQ1o!sP0L!sP%L!sP'iQ1og0146!#5u'!v]-3O3S1x!s@77O3S1y!s=4!#6+&S1zO2S1{O2S1|g01Gm!yu'3Q!~U%}g004_S1~Q1OQ1NO2O2S20g01AP!sQ$~!sQ$>O2S21!s7$!t8%J!xB$FO2S22!tn%23!{F'1Bn!sX&4!t<'_Q1jO2S25!{j+7ZS26Q1bO2S27!sM'h!#4x$:BQ17!u;$]O1S28O2S29Q26O2S2:O2S2;!sW$1!t%'bO2!se'>!u7%<!sx&2:!tG&=!|b'jg01D>O2g01EOO2S2!tw$?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2E!{H%21Q2E!x30S!x3%S!x3&!sG&:Q23Q2D!sP0W!sP%W!sP'!sG%:Q24Q2C!sP0[!sP%[!sP'!sG%:Q25Q2B!sP0_!sP%_!sP'!sG%:Q27Q2A!sP0c!sP%c!sP'!sG%:Q2;Q2@!sP0g!sP%g!sP'!sG%:Q2<Q2?!sP0k!sP%k!sP'!sG%:Q2=Q2>!sP0o!sP%o!sP'=Q2>g01IHfrfq!vy%1;Q1F!wf$Fg01J]S2FfrO1O2S2G!xK&<Q2GQ1M!s=%Q1UO2!sa4Q2Ffs!s\%H!s\,HQ1M!s=%!s\$!ti0t!ti%t!}<'!sr1u!#=u$!yQ'!s='v!sr%M!s/'U!yd$Ko!}6+fwfWfvg01MDQ10fw!s?,uO4O5!zx'<Q2F!#:Y-2I!}7$Q2Ffw!t$%!sK&fwO1Q1M!s<&2I!#A:$15QS2J!ss,1<Q1GQ2Ffx!uy%KQ1M!s2'LQ1C!sw&DQ2K!vZ+!sb$2L!se-IO2!~x%2M!tP,M!#>I,2N!sg&S2O!sj1X!sW&[!sG+P!sG1c!sG&g!sG+Q!sG1n!sG$!#:M%!sJ'Rg015lS2SO2S2TO2S2UO2S2V!uz$6HS2Wg016oS2Xg017Gg017gS2YQ10g018GS2Z!sP$8f!#;a&2S2[g01:4S2\O2Q1~Q19Q2[O1S2]!s1$\!sK%^g01;FS2_Q2ZQ10Q2XQ19Q1~g01;kQ2[Q2]g00B[S2`!sE$]O2Q2\!sh'Q!s<%!sv+O<p,4HlenO4S2aQ2^Q2W!#7x%2Zp,1kg00I1S2bO3S2c!s@3HRS2dQ2dQ2b!yB%eO3S2f!sJ,!sB+3S2gO2S2hO2Q1|g01<MS2iQ2cQ2hQ1xQ1{Q!uH+!sd$O1!uM$2Q10O1Q2ZQ2Zg01=5!#9K'f1!sI$f0O1!#H`$2Zf1f0O3g01=R!s1$2O3i201ypB0120i211x!s1$1S2j!tl$!#:9'!v4'!{\&2S2kQ2bQ13!s@'3O2O<Q2iQ2fQ2gQ1yQ1z!u$A!t03kQ2eQ17!sw'7!sw%!shR!vl%!{^'!sr'!{l'O<O6O6p,2HkO4S2l!w0%>5S2m!#<q&!#<R$!u^-nQ2m!y}&o!sE&2]O2S2p!s?$\!s[-!zA+qg00@1S2r!#<]+s!sL'>!|\&3!s?$!sx'!|A$tpB1000!s+%S2ug01Fa!v1$8O2S2v!#=m&7!s^,8!{p&3Q29O2!sf1w!t6'7O2S2xQ2Sg01GI!sw%f1O3pB0000i222Ha!xf$2S2yQ!sP$!t-'!s{/!sF$zg00@b!#FX'2{!t3'Z!uN,B!s1,f!tc3|Q2rQ1LQ1NO2S2}!sN'L!sY,NO2Q1}!s\1~p-0!x8$0!~~$0F1S3!s-$QS31g00IPS32g00J<S33!sI%_I!s-%`!{u%BO2g00GiS34!~T$dQ2eO1S35O2S36O3Q!s^$Q!sD&eO2S37!s4'bO2S38O3S39O3g00JeS3:O2S3;Q30Q31Q!s/-g00KQS3<Q31O1O3O3!sX$L1S3=!s9$g00LQS3>!t;$>!tq%LoS3?Q10f3O2S3@f2g00MMS3A!{N$O4f1Q!s2+g00MkS3B!s5$g00NIS3Cg00NmS3D!s;'OXS3Eg00P7S3FQ3Fg00PWS3Gg00XNS3HQ!sQ&Q3EQ!sG$Q!sB$Q[S3I!sB:R?S3J!t}%U6S3K!vs$@O2S3Lg00SMS3Mg00RjS3N!~n'S3O!t~$T4S3PO7Q!tF9Q!tA9Q!t<$Q3LQ3MQ!sz&7O2S3QO4Q!su%!s^L!#;K'3R!sc&O7O7g00TTS3SQ3FO1Q3C!tkV!t,%FO2S3Tg00WCS3Ug00UYS3V!sG$TQ!vH&5!tQ+WO3S3X!tV&S3YQ!tP`Og00`[S3Z!t7'6O2S3[!t,+\!t,,!xd;WjS3]!sB7f5O6!tMBV!s+-[g00V<S3^!v9-BO2S3_Q3LO3O3Q3_O3Q3U!s]2Q3TO3S3`Q!v9%a!wi,8O8O8g00Y2!tR,GO2S3bg00YTf0f2Q2`g00ZFS3cg00ZfS3dO2Q12Q!s6$[Ff0f2O2Q3dO3dg00\!~k%3f1O3O4S3ei234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__p!sP%9!#4m-!#_/+!#NA$!s60!#^{+2!#^{0Q1!#Fc+f2!s8%~Q13f2O2S3fQ11f6!sJ$<Q1<f3Q1?Q1Bf5!sO%BO2!s?,FO2f4O2S3gO2!#7D0!#88,6!s+$7!s+$8!s+$9!#H7%!#F0+p+01D!{;%hQ1M!s5+!#F3%!#=,'!sO'Q1>f9f=f^O7i2:7__arith!vw$:i2;7__sat10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@5cstr!sh%@i2A!s5$!t0%Ai2B4cstr!s4$Bi2C3Hk!sA%Ci2D5Hlen!s5%DQ2JQ2OQ2VQ!#D0%lQ1|Q!#>r'2nQ2oQ!#>N,2qQ2sQ2uQ2vQ2wQ2yQ2zQ2{Q2|Q2}Q2~g00ASS3i!#;N'3jQ!#dE&Q1N!#TG$3kO!#V6'!#I`$?!sB$e!s\,lO!#Ik$O3!#;n%3mg00B4S3n!sK,o!#>t&NO2Q2!#<@&3pg01>Z!sM,q!sM$!tJ$!#K&$!s4%O!z8&O!#7x%r!yH'S3sg01?A!sh,tQ3k!u#&3l!u:$!sP'ug01?g!sP,v!sP,1OQ1L!sP,wg00DAS3xg00D]S3y!s[,zeS3{Q3zQ3i!#?d'3|!vV-B!tB$!vS,Z!vS'BQ1fO2Q1J!s^,}!vS/~Q3n!sA%!#3T$C5g00C[O2S40!v['BO2eO3S41!#Qr&3Q3}!}:%3}!sE$O2S42Q3xQ3y!t6+43eS44Q43!u'$!#D9%45!u'-F!u'2>!u''F!xX$!sY%O2Q22!u$-46!u$$>Q1FQ!tq,F!tq&7Q1:Q2tQ1~Q22!sf&S48!ti'!tT'9eS4:Q4!#4I1!s%:!#@l%2!#A\0d!s%035O1S4;O1S4<O1S4=O1S4>O1S4?O!s_74?O1S4@O1S4AO2S4B!sD-bO1O2S4C!#9,$:O2S4D!tS&!s/~!s/a!v<A!s%+4AO1S4EO1S4FO1S4GO1S4H!#f<%4IO1S4JO2S4K!st04IO2S4L!s:1!x6$M!s:&4BQ38O3S4N!#EL$!vU&O!tu'!s/~!s/~!s/~!s/MD!s/~!s/iO!s/~!s/i!u&4!|='g00f>S4P!s1&g!s-%gH!#GW&4Q!{U'=O2S4RO3S4S!{n1<O2S4T!s4';O2S4UO3S4V!{l+W!tC2Q4R!s/'TQ!tJ$Q4QQ4UO3O3S4X!s^+Y!u+'!s/4!~L24EO2S4ZQ4S!sb+[!sY'[!tK4!t?+ZO3S4\Q!tx-]!sS4ZQ!t_-^!s{'!s/P]!tY3!s/,D!s/~!s/h!v#,\Q4R!v#+_!sN'!s/>!x+5_!s/X!xb;>O2S4`Q4N!td+a!sY'!s/+W!s/=!wJ+]!s/4!sA+!x:5!uK5!t:>!sA+!uoYD!s/~!s/i!{75!vb+!|9t!~k=!w76!s/+!u&5W!swF!uN~!uN4!vb~!vbX!vP4!~a,B!s/'`Q38!#@t,b!sY'b!st4!w'~!w'X!~Kb!y\5!vV5_!s/~!s/3b!t^=!sA+!u<5!u`5!v>GW!t:F!tC5!uNYY!snj!t$}!y%5!y2>!#9k4!~K~!~KN!#<A2H!#P9+6Q37!~A-c!sa'c!sa3!#M,'!#Lz/!sk+9!#L~$S4d!sr+e!sr'e!t^3!#35~!#35~!#35:!vT+!xx5!sA+_!s/~!s/3e!t^=!sA+!#35~!#35%e!tC=!uNY!#35~!#35q!|W4!vG?!s/>!sn5!vb~!vb~!vbW!#3G=!s/5!~&k!|JG_!s/~!s/3!#3bF!~&k!#:U~!#:UU!xo6!|e>!sw>!uN~!uN4!za>!#?%4!~&~!~&~!~&W!#JZ=!~&}!#G]F_!s/~!s/3!#JuF!~&~!~&~!~&E!xo5!#Tb~!#Tb~!#Tb~!#TbQ!#^I>!vb~!vbOD!s/~!s/i!~&Y!#aFF!~&kW!t:F!tC5!uNYY!snXD!s/~!s/i!~&~!~&i!#Sp+KQ!#SL,f!sN'f!si4!~@~!~@~!~@~!~@q!w75W!sA4!~@~!~@'f!tC=!~@~!~@~!~@{!s/~!s/j!wd}!sn>!#3G=!s/5!zjG!{H5Y!tC=!{6>!uNYD!s/~!s/i!#9`~!#9`V!xo5!u&5!#9J~!#9J~!#9J~!#9Jd!~&t!$%0~!$%0~!$%0~!$%0~!$%0~!$%0~!$%0~!$%0SD!s/~!s/i!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&C!s/'!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&K!%3V-!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$mQ!%Uk%Q!%Uf,!s+'!%UG$f4!s62;Q!%V%$:O2S4gO4O4f2!sI26!sI&8O2S4h!sI$1!t&85!t&:;O2S4i!s_$3!sI27!sI&9O2S4jO4O4O4Q!%W4%!%Qx;!%R7V!%R+$S!%{/,4kO2S4lQ3MQ3O!%R?&4m!%R?+!svF\O2S4n!si$V!s=-5Q15Q4kO1S4oO1O2!s>'lO2S4pO3S4q!%QL&8!%T^C!s=9!twRSQ!tX%S4r!ug0!tN\!tC@4lQ3Z!vt/s!t4'g00V_S4t!sz[4n!%ZM'!%Vb8=O6!uL{3O!tP$l!uL+u!t4+!uGW3OQ3U!uG,S4v!uwBn!tM0O7S4w!u_[g00Q7S4x!yq:O6S4y!yvI4q!{d-^!wo&4rO3Q4nO3!y|~!v_+!|Y'S4z!%^:a!su$!xM,{!xM,vO8!u:F!%bnV!}U+kO1S4|O2S4}!}X0!s}X!sj&!%cbH!sS&!%cR-S4~!udx!y=%LQ4l!%`H%W!tpH!s^&W!#7m,!%CS$50O3S51!sq$L!u6+!u1D\!sHC4w!sHD!v?D!|l:!x}F4oO2S52Q3MQ4}!uL'6!wWw!t3%!z&a!sj&!z&I!sS&!z&/!vfD!#6Z\p!{fIp!#6W1!t`,!{J]aQ!zZ%!%ho4`Q3L!#5u%S54!{fN54Q3R!|F&!%iL2!s$9Q3bQ3e!%hZ$!%hN$!%hE$!%h=$!%h5$!%h,&E4__x4!s4$Ei2F4__x!sN%Fi2G4__x!sV%Gi2H4__x!s^%Hi2I4__x8!s4$Ii2J4__x9!s4$Ji2K5__x10!s5$Ki2L!s5$!%i9$L!%i?6!s%;2Q10f6!%cN$5!&#x%f5Q1<f:f6!%]_+!s?&7!sO&6!s6&<!%as,Q1~f8!%bZ$5!&8~$~f9f7O2f>!%bh&!%i~%9O2S58!%`,'!&>z$~f8f:!%i]+!t/&:!t/$g00\QS59!%_;%5!&;''<f>f:O2S5!%id$?f;f?O2f9!u//;Q13Q5;!%zT&f<O2S5<!s3&;!%ju0!%lO+>!u`&=!s90!%lb+>!%lb2!&2C%f:f=O2!uI%!s6$8f9O2!uP%!uu&8O!&5m'3f=!ur%=f?!sm+!t-$B!%n/1B!tK/B!tK3!s<%fCO3Q!vD'!sa,C!sq2C!sq/C!sq3!tg'B!tg%BfC!uV0!%n[%!%by%5>f?O2S5?!&C2$!sD$5>fAO2fBO2S5@!u}'Q5@!%x'+Q5?!%o6;!s+e!%ox6E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!%pP'3rQ3lQ1K!%p,'p+01PQ1Np,1jQ1OQ2I!%pY%P!%pI'P!%pI$8f9f:f;f<f=fEfGfjfnfop+01Np+01Op,2HjOJ!%p]$!vx1!%qc&O!#<r$A!t0&!s5&BQ!&8B&2NQ5AO2O2ei2M3H!%qA%Mi2N2H9!s2$Ni2O2H8!s2$Oi2P2H7!s2$Pi2Q2H6!s2$Qi2R2H5!s2$Ri2S2H!#4t$Si2T2H!#5-$Ti2U2H!%r#$Ui2V2H!%qZ$Vi2W2H!tF%Wi2X1H!s1$X!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!%qt$PQ2U!%qti!#5Y2!#wK$3!%@F-!$k3$C!%Kj%S5CQ3:O2!#wl+!#UN8?Q10f4O2f2!&'u+S5Df1Q3@O!#SlD!#;'EXQ50!#:/%!%}6$UO2S5E!#Gh&5F!#Bhd!tUG[Q5EO3S5G!#D6/!#=\_!#=N%!sr'S5H!#Q#:6!#Q#$!#<]P!#<U$!#;I9!&DU+f1O2f2O!&DK$S5I!#7B%!&C['f!s@%f5!#5R-3gf5O2f6O2f7!%|~ME!#3Z'1;Q1[Q3hO2Q1X!%|w+!%|g0<f^fqO!}p%:!|]dQQ2T!|]jQ3|Q3~Q41Q42Q!%v'%jQ3mQ3oQ3pQ3qQ3sQ3tQ3uQ3vQ3wQ!%xT$45Q46Q47Q48Q!%tvL!s%%!}h2!%JL+!%KJ$@O2S5J!sC'T!}|&!$v5&5K!sf4Z!s/&!s[,UQ!%tj$!s[+L!s[&!s/+!%s444J!#\i$!$wP&!tb0G!s@,M!t<4T!%LS'!tB-!t?'K!tH3!s/,K!sJ~!sJ~!sJ~!sJ~!sJi!$1~~!$1~<!#hv>!s+$4hf=!#:S+!#i''4gf=!#:v%<O2!#h{:!s60!sV'=!sV%!#i24!t#%j!t>0!#i?&4i!s=/!#i5$!st$7!st%!#hxY!#f:S1A!#B9$MQ3MQ!#gb~!#gb75Q4|!tN%N!#gbh!#g5+Q!#g0\5M!#=~'!#=/8?!#g0_!#f[g!tr+S5O!#?VAM!#f[25P!u2]!#f:^5NO3Q5M!#f:d!#eeD!#e8,5O!#e8{!#qO-EO2S5Q!#b]R!#b?$5Q!#[g5!tv9!#FwEY!ub~[!#H]&^O2O3S5R!ub$!#tI,1\O1S5S!~3%T!#\qH!#4:&!s]'U!s{$[!v2L!#IaD5P!sjD!usFL!#_@%V!wz$U!#J'3!t$V5T!#Jw9!tt]!#aG05Q!}&&S5W!#`r'5G!t>h`!sr$W!#M'I5H!v%BV!#b]M!#M&[F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Li2Y5__x1!&L]$Yi2Z!s5$!&L^$Z!#Mr9!s%=!#b6'9Q1<f<!#b6/56Q5=!s2'!#am+;O2f@!#aB'!#ac$5<Q1~f<!#a\/!#aA-@!#aA$X!#aA'AO2f=!#aA4XO2Q!#a7'?!#a75;Q1<f=f<!#OM$!s6&7f8!su&2!#PV/8!#bN$!&nx%!&Nx,9!#aN09Q1^!#^U$Q1;fC!sE'~Q13f:O!#__,C!s=$fCfA!t:,f?f@O2f!&a|$fFf@!tS0<Q5>fE!sF'!#_L'!#`5$U!sl/!#`D%Y!s]'YfFO2fG!#`p6@!&PM$AO2S5ZfBO2f!&n^&<fCfDO2Q5Z!#`T}!s+/!#``fY!s+$Z!#T8'!#`l+hQ1b!#`]&!#`j%fQ1c!#`j:5f6f7f8f9f=fGfHfIfRfjfnfqfup+01Bp+01FON!#Tl$!vs&5B!&pi-!#`G%!sH$M!s+$!sT%O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!#_WdRQ2S!#_Wy1!#Tp4UQ5C!#RV'!#_L9!#_0$!#_W35O2f5!#Jj,3!#J_-!#JOB!#>wE!#7D?!#>$-TO2S5[!#9:J!#_o`5[Q3Ug01@M!v#$L!#?g&m!#?g$\!#9tI!t2A!#;\$\!#ImA7!#_v+!#9t_!#9265I!#3b%1!#5~$5O2Q3fQ1;f7Q1kf6!ug%!#4T34!#4T$!#_|%Q1kf7!sP&f9!#4J?!#3ZB!#`<$!&{/%!#`?$j!'6d&!#`E:Rf^fdO!#`A$!#`G`3x!#SX$!{?$1!#m:-IQ1>fxO2S5]!&~|+5^!&~|-5]!#r$'!#4+$^Q1P!sD&R!sD8!&~V+!sD7!#4h,!sD6!&~P/!sG&2SO2!s$'eQ1vQ30Q2Y!xX%O2S5_g01A0S5`!xn'CQ1DO4Q30Q5_Q!s=,PQ1R!s=6XQ1[!s=6cQ1g!s=6n!':5&Q3<Q5_!#Z1-Q!vc,3e!',M%!s9/i2[2F!wf%[i2\2F!#AG$\i2]2F!#|[$]!&|L$n20110!s#$12!s/&!s^$Xi2^2B!#}M$^i2_2B!{v%_!s^+0!s^50!s^$`2B!|P%`!sR'1!sR<a2B!}&%a!sR+1!sR;b2B!}\%b!u2?!sR%c2B!$$G$c!sREd2B!#DP$d!sREe2B!vj%e!sREf2B!w2%f!w2Eg2H!&l=$gi2h2Hc!s2$hi2i2P!w>%ii2j2P!vv%j!vvEk2P!vv%k!tvEl2P!vv%l!wJEm2P!vv%m!sREn2P!vv%n!sREo2P!vv%o!sREp2P!vv%p!sR?!vv%q3Hne!sS$qi2r3Hc'!s3$ri2s1c!s1$so").
Qed.

Lemma dw_frame : forall c q, (c = 0 \/ c = 2 \/ c = 1) -> 0 <= q < NF c -> (c <> K \/ q <> pos) ->
  disjoint_from (sm_W K FSB pos usp) (frame_addr FSB c q) (fsz c)
  /\ disjoint_from (sm_W K FSB pos usp) (shad (frame_addr FSB c q)) (fsz c / 8).
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#&<wp%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g003NS11g000NS12Q10f1g0030S13O3Q11Q!s;,1HS14g001fS15g002KS16O1O1S17O3!sO'Q14Q!s=$3O2O2g003hS18g004CS19Q13f1!s=$4_S1:!s~$5;S1;f2O1O2O2Q!t[$6FS1<!sx&3g00lkS1=p,1k!s~$1Q!sC+2g000hS1>g007=S1?g00n[g00okp,2Σ!sZ$2O1S1@p,1jO2S1AQ1;Q!st+1S1BO2S1CO3O!tg%kMQ18Q19Q1?Q!sv$gfg00i3S1D!sy$!s[%Eg009eS1F!uf$5!s%'!v-&GO1S1HO1S1I!t9,2O2S1JQ1IO2S1K!t,$E!sd1!s%5!sj$L!s{%MO1!s$/S1NO2S1OO2S1P!u%'O!u%%mK!t&$!tH+S1QQ1CO2S1RO2S1S!uX-R!ww+2S1T!tdI!s%&g009@S1UQ1G!ti1!tw3VO2S1WO2S1X!tH'Wg00=5S1Y!tw/Q1CO3S1ZO2S1[!tr-Zg00:_S1\!w~0]O2S1^!u$PQ1U!s/4!s5+!s8%!x0&_!u2'`!uO=!s$/S1aO2S1bO2S1c!u1%g00;kS1dQ1EO1S1eQ1dQ1ZO1S1fO2S1g!uW-fg008cS1hQ1]!y7&iO2S1j!sZ$bO1S1kO2S1l!s}%j>Q!zK0mg0118S1np,3usp!v'4U!s+'!uS&oO1S1p!u3/qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2!u,$PQ1yQ18g011US1zg012i!x5-EQ1C!tZ%O4S1{Q!xU$f6f5O3S1|Q1\f6O1O3Q1zQ1{!uZ$|O1Q1h!s@&!uy$O3O2f0!t9+Q1SQ1x!s/$!s[%!sy$:f9O3S1}Q1\f:!sy2}!sy+:!sy2!sp+XQ1w!sy3>f=O3S1~Q1\f>!sy2~!sy+>!sy2!sp+[Q1v!sy3BfAO3S20Q1\fB!sy120!sy+B!sy2!sp+cQ1u!sy3FfEO3S21Q1\fF!sy21!sy+F!sy2!sp+gQ1t!sy3JfIO3S22Q1\fJ!sy22!sy+J!sy2!sp+lQ1s!sy3NfMO3S23Q1\fN!sy23!sy+N!sy2lQ1sg0146!#9v'!yq-3O3S24!s@77O3S25!s=4!#:,&S26O2S27O2S28g01Gm!}7'3!#5r$29Q1:Q1CQ1BO2O2S2:g01A!#6Y$:!sL$EO2S2;!s7$!t3%>!{Q$NO2S2<!ti&=!s|%g01Bn!sX&>!t7'bQ1mO2S2?!sJ'07ZS2@Q1eO2S2A!sM'k!#7k$:BS2BQ17!u9$`O1S2!tt$DQ2@O2S2!t%$F!sZ$1!t+'eO2!sh'E!u:%G!s{&2E!tJ&H!#3z&mg01D>O2g01EOO2S2IO2S2JO2S2KO2S2LO2S2MO2S2!uV$!sI$P!~]%2;Q2P!xZ3UfTO3S2QQ1\fU!xZ2Q!xZ+U!xZ1!sp+2=Q2O!sy3YfXO3S2RQ1\fY!sy2R!sy+Y!sy2!sp'2>Q2N!sy3]f\O3S2SQ1\f]!sy2S!sy+]!sy2!sp'2?Q2M!sy3af`O3S2TQ1\fa!sy2T!sy+a!sy2!sp'2AQ2L!sy3efdO3S2UQ1\fe!sy2U!sy+e!sy2!sp'2FQ2K!sy3ifhO3S2VQ1\fi!sy2V!sy+i!sy2!sp'2GQ2J!sy3mflO3S2WQ1\fm!sy2W!sy+m!sy2!sp'2HQ2I!sy3qfpO3S2XQ1\fq!sy2X!sy+q!sy2HQ2Ig01MdQ1EftfsfrfqO5Q!|]&W!t&&tfsO3S2Y!|2&?Q2YQ1\ftO1O2!#?+$g01O=O2S2Z!#Ea$!sf1uftO3S2[!sf,[Q1\fu!sf$2Z!sW&!uC-vfuO3S2\Q1\fv!uC2\!uC+v!uC1!t@/wfvO3!t=+!s:%xfwO3Q1\fx!tF+g01PTQ1EfyfxfN!s\$6!u3'!#?\$Y!sD&O3O1S2]!u8,]!tS&y!tS'2Q1k!us/!sf-zfy!sf%^!sf,^!sf&z!sf1!v$3{fzO3S2_Q1\f{!v$2_!v$+{!v$5!tM-|f{!#Hr$!v,'!s?'}f|O!#9C+}!tX1g01R0Q1Ef~!#8a'f}Q1Cf|f\f{f[fzO:!#6?&!w%'~f}O3S2`Q1\f~!t@%Z!tE&^Q2`!#LF$1SNQ1Ep+01@!t$,~Q1CfTf}f]!t-%O;!t&-!t~&!sY$f~!vi%a!u+%!s:$!u/-f!t=&jQ2a!t=&U1S2b!sQ&A!sQ$g01GIS2cQ17!s;$!#;Z'!s4&!#O#-!s9&!#Nf'!s6&!#Ni+!t=$3Q17O2S2df~!sM,B!sp$g016HS2eg016oS2fg017Gg017gS2gQ10g018GS2h!tz$8f!#Es&2S2ig01:4S2jO2Q1:Q1=Q2iO1S2k!s1$j!sK%lg01;FS2mQ2hQ10Q2fQ1=Q1:g01;kQ2iQ2kg00B[S2n!sE$kO2Q2j!sh'Q!s<%!sv+O<p,4HlenO4S2oQ2lQ2e!v%&2hp,1kg00I1S2pO3S2q!s@3HRS2rQ2rQ2pO1O1S2sO3S2t!sJ,!sB+3S2uO2S2vO2Q28g01<MS2wQ2qQ2vQ24Q27Q!uH+!sd$O1!uM$2Q10O1Q2hQ2hg01=!#@C+f1!sI$f0!|3%2Q2hf1f0!wF$=R!s1$2O3i201ypB0120i211x!s1$1S2x!tl$!#A1'!v4'!#Ol'2yQ2pQ13!s@'3O2O<Q2wQ2tQ2uQ25Q26!u$A!t03yQ2sQ17!sw'7!sw%!shR!vl%!zL'!sr'!#QL&O<O6O6p,2HkO4S2z!w0%>5S2{!#Ci&!zy%!u^-|Q2{!y}&}!sE&2kO2S2~!s?$j!s[-!zA'30g00@1S31!#CZ'3!{|+E!|/,N!s1+2<O2pB1000!s+%S33g01FaS34!v1$CO2S35!#Dj&7O2S36!sa'C!{s&3Q2D!sl37Q2dg015lS38Q!~=$Q2Cf1O3pB0000i222Ha!xa$2S39Q2dQ3!#FF&!ss0!sF$:g00@bS3;!#3A%K!#3l%!uE'!s;'!s8,IO2S3<!s4'!#4L&M!#4L'!t{/Q3;!#Qh'3=!sZ']O2S3>Q!sk,iO2S3?!u\1@Q31Q1AQ1BO2S3A!sQ'A!tW,BO2Q29!s\1Bg00KQS3Cg00FQS3DO1g00L1S3EQ!s3&MMS3F!z'$g00MkS3G!s3'Q[S3Hg00NmS3I!s;'OXS3Jg00P7S3KQ3Kg00PWS3Lg00R?S3M!#^d$RjS3N!|B'S3Og00WCS3PQ!s<&!xL$QO4g00T4S3RO7S3Sg00Y2Q!t9&Q3LO2S3Tg00YTf0f2Q2ng00ZFS3Ug00ZfS3VO2Q12Q!s6$[Ff0f2O2Q3VO3dg00\!#3$$3f1O3O4S3Wi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q2df0i267__arith!s<$6i276__sat9!s6$7i287!s6$10!s7$8S3Xi29!s:&1!s:$9i2:!s7&2!s7$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=5cstr!sh%=i2>!s5$!t3%>i2?4cstr!s4$?i2@3Hk!sA%@i2A5Hlen!s5%Ai2B1E!{b$Bf0O1!#:~/B!#:~1B!#:~0!sP-C!#P;$3Y!s90!#P7'3Z!vK$!sC,D!sV&[Q!#9D%zQ28Q!#4-'2|Q2}Q!#3b,30Q32Q33Q35Q37Q39Q3:Q!}9+!|Y'S3\!}<0M!}<$!}15O!}18S3]Q3X!wW%!wL%!wA%!w6%!w,%!v|%!vt%!vm%!vd%S3^!vb/!u]-!uz,_Q!sK/n20010!s#$211000!s'$i2C1H!sK$C!sK=O3!#4K&B!#@8&O2O2!vih!#W3&S3`!vi0J!vi:L!vi:aQ34!tk&KO2Q!#7N&!sY%!#7P'!u6'M!#5]3!#7&$!#Bi'N!#7T+!#7N$!#7K0!sn'N!sn0122Q3=Q3@Q3AQ3B!#3~$F1S3bQ3Dg00G=S3cg00GiS3dQ10Q2pO2S3eg00IPS3fg00J<S3gQ10Q3eQ!sJ&sO2S3hO3g00JeS3i!wA$3CQ3DO1O3Q!#65+LoS3jQ10f!vX$!#62'NIS3k!#4r+JQ3K!s%$LQ!s=;Sg00TTS3lQ3KO1!sM:g01UR!s?7O5Q!s`+H!t/9M!uX$OQ3Pg00U6S3mQ10Q16O2S3nO4Q3RO7O8O8!soQV<S3o!s7$N!#?e&MO1S3pO2Q3nO3!t#&S3qO8Q3TQ3W!|Z$!#5G$!#5<$5i2D4__x1!xc$DS3r!wI$!xi,f2O2S3s!yQ0!z`&FQ3pf1!y#2DS3tf0!yG,PO2S3uf3O!#6v$6!s+$7!s+$8!~h;i2E!#71%5!s7$Ei2F!s7&!sf%F!s+$!#32;!s+$C!|l0AO1O2e!}whI!#?u6I!}t:K!#?j9!|C-!{@&!{>'Q!#>H%!{7'!xyCg00`[S3v!xs'IO2S3w!xi&!xd;!#Ch&!sS$xf!#:H$!wb0S3y!s/$!#7OSO4!uz3A!uz+Q2b!#BZ$!#DR%!#Gy+!w^^`Q3a!#9M[!#880!#H_-3zO2S3{!ti`4!sz1Q36Q2|!wB&3z!#77<!#TL+!#7;83{!#7%0\Q3]!#7/1!y3$bQ3DQ3cQ3eQ3fQ!#6f2rQ2sO1S3|O2S3}O3Q!#6i>QS3~!se$!z\%f1Q!s6&!s<02Q!#77$2O2S40O4f2!sA'O4O4!{9,!#7EP!#5bBvQ3Q!{W+!#7j?!#6VEQ!#7B%pO2S41!#6A&42!#7ALvQ!#7z9!ta9!t%/q!sW%!}k9!#7I$i2G4__x2!s4$G!xX'6Q3s!yo%f!#3r3s!#7W/2!#4;2!#7]$!s+$Gf!#nD,3zf5f;O!tK%!#7^G!s+$E!s+$!#7HH3>e!~Yf!#4W\3?!#A7+C!#H=2!#\z%3YQ3ZO2Q2dp!#\o$!#EQ,3O3!#EI/!sV$[Q3_!#I31E!#I]1E!#F4+!#I,1F!sP%!#:FfO!#:F6O!#:F9Q!#:F9!#H|Z43!#H|6F!un-!sH/!#HT8!#HtTC!#HtkL!v[7L!v[:N!v[:4!#HK+!#Hn/N!#Hn4O!#HnBP!#Hn?3u!#Hd=3rQ!#Br0RO2!#BoP!s+$!~7O!vT/CO1O2S44eQ44!#gu+D!sA%3S45Q10Q1d!y@%0!s[&F!s3&]!#e~$5QS4!#m6$!#hi%f3f!s|$7Q1J!wl&Kf3O2O2S48!sO,47Q1R!sF&T!sF'9!sF1!#jF&?Q1Zf0O2S4:!sP';!sP1f!sP,fQ1hf!#BL$O2S4<!sX'=!sX1r!sX$!$,,$!sI'>Q38O2S4?O2S4@O2S4AO2S4BO2!uW02Q1hf!yn'S4C!u_/2!s:%D!t;-C!u_/!sF&E!sF1!u_&4:!sF'F!sF1!uU&4<!sF'G!sF1!uC0!sI&H!uC&IO2S4JO2S4KO2S4LO2Q46Q48Q4B!#dK&!xF$H!#`E$2!$;~%!s:+3S4MeS4NQ4M!sV'!y@'I!sJ%3S4O!sa+4Q4OO3S4PeS4QQ4P!~F/p-0!#;\%!#A9+!#A3'h!s/'!#A9'p!z]%RQ3eO3O3S4SQ3i!#A<-S4T!#Hj+!#A&-jQ10f3O2S4Uf3!#@v+f1Q40!#@{E!#?,=g00UYS4V!t5$!#?u$!$4x%2S4W!#I`&VO2S4XO3Q3P!#?X+!#A7_!t@%!s+&WQ!#Pk%w!tR'GO2S4Y!vD%ZQ3wO3S4[Q3P!sX-!th%NO2S4\!#Q7+4]!te'g00XNS4^!#Sg80WjS4_!sB7f5O6!u2B[!u~0S4`!#B]&!#B+>!#A|$i2H4__x!#:0$Hi2I4__p!#Rq$I!ye0!}Q%1!wB$f0!~m,!}e$FQ1I!x~%aO2!#94%!s?$NO!$Cl$f5!sV,3!sV&4!sB%IO2!#Bx@!s+$H!s+$I!#y_%?f7f5O2S4b!~z&!$:&+f7fCp+01DO!#8-$!s+%?i2J5heq_a!s5$Ji2K6heq_fc!s6$K!}i$9Q4AQ!}?%!|i%3AQ3B!u|10Q!{z:4Uf4!{p0!|9/4O2S4c!#J1-S4d!|7aQ!|20_O2S4eQ4XO3S4f!{}|4YO3S4g!#Yl,!#rS$3S4h!{t$f!zB+i!tF+!{Y9Q!{T:6!{TDh!{T2j!{TM!{L'L4__x4!s4$L!{R7!y|'3!{U7!{O%k!uu,Q1?f4!sP$!{R%6!{R-!xi%l!sS,!{RLL!{X/4b!#;'%EQ1CQ1Qf7fCf{O!#@K$6i2M!#m-$!ui%M!{J%!{@-;Q4@!{@0!#9_%]O2S4m!#9P%2Q1]O3S4neS4oQ4n!{e%g00ASS4p!#r\'4q!$NO'Q!$#U%S4r!#Fj&!sM$?!~@$BQ1h!s\,sO2Q1CO2O3!ul%S4tg00B4S4u!sK,v!#Z<&BO2Q2:!sP'wg01>Z!sM,x!sM$!tJ$!#>x$!s4%C!wm&C!#rV$4y!w-'S4zg01?A!sh,{Q4r!u#&4s!u:$!sP'|g01?g!sP,}!sP,1CQ1A!sP,~g00DAS50g00D]S5!#uw+52eS53Q52!yi0!#^+3!#3>$df1Q4U!~kE!|U:!#3&Fn!#3,&!$L`%2S54O3S55!}j$W!#3/'!sq@g!},0O7S56!~A+56!}6O!}-%S57!v=0!#D,'0f!tp$8f!|]$9Q4kf0!|i&!#9|&f2!#I>$!sE$l!#e`4!|[5S59f0f;Q1Zf<f>fCO!#e6$6!s{,=f;O2!#G:1:O2f=O2O2ei2N2H!uH%Ni2O2H!uZ%Oi2P2H!#Jn$Pi2Q2H!#v2$Qi2R2H!#b;$R!s+$Ci2S!}[%!s<%Si2T!#9y$k!s6$T!}k4=Q4?!}k0!}L-Q3;f4!#cK$5:!t~$!#3p$5;!#Nc-f6!sI&!$%225=Q4pf5!#=@%!~++I!~+%5>O1S5?!~u&6!~-'IQ5<O2Q1>!s}+@!~,,Q4u!s=$!#{n$C5g00C[O2Q3xeS5AO3!$9X&3Q5@O2Q1:Q5@!#dI&50Q51f7!s{&BeQ5BQ4qQ4tQ4vQ4wQ4xQ4zQ4{Q4|Q4}Q4~Q!|k$!#7Y3!s%:!#G/2!#F~'rQ3|O1S5CO1S5DO2S5E!sJ05CO2S5F!s:'}!#GN%!#ae%S5G!t%<5DO1S5HO2!s?&!sk,hQ4R!sk0I!sk&!s/,G!s/4!sJ>!s\Y!sJ~!sJ4!s8A!#K1&!s$%S5J!s1'!s$O!#Kk8!#eu/4!#Bh%8O2S5K!#eu$!sG06!sG&:O2S5LO4!#CJ-!#Li3<O2f<!#Ct,5!s>&9O2S5MO4f3!t+27!sG&;O2S5NO4!#g:{!#86'U!$[I,5O!#8C$Pg00SMS5QQ3O!#Au&5R!#f]I!#NK&!ss'SQ5Q!#E[05Q1o!sB%TQ41O3S5U!#g3'!#E\C!s=9!tlT!#Sm$S5VQ!u\/!tN\!tC@5PQ3v!t3,!#OO,V_S5W!sw[5S!sw'!#GI9>O6S5X!uL{!#l6$5P!#J]2!uGW!#mm$!uG,!utAS!tG0!uV]g00Q7S5Y!yh:O6!yjI5U!{H-o!wf&5VO3Q5S!#U7'!trF!t2@5!#VC+!{&%5OO2S5Z!#My&aO2S5[O3S5\!#O6l5ZQ!#Y4S!#EUV5\!uT$e!xmH!}y&oO2S5]!yM$Z!xx+!ujag!st$]!v^he!#GY1!#G#,!s$5!#G9Ri2U4__x!sF%Ui2V4__x6!s4$Vi2W4__x7!s4$Wi2X4__x8!s4$Xi2Y4__x9!s4$Yi2Z5__x1!#jL$Zi2[!s5$!#Zs$[i2\!s5$!#vD$\!s+$I!#B%J!#D@$9!#s$%!s3$;Q1?f8!#;@$^!#M3'5_!sE&:!sR/=!#E6%`!#Db%1:f;!#O',f<f=O2f?!#F'&!#w|%<O!$WF'3f>O2Q1:f>!#He$!sN&5`g00\QS5a!s_'!#FN$?!sx%S5b!#FB$f>f@!t/%!#F5'!#Ir$5f6O2Q1?f;!}$$!#Iy&f<!#UV$6!#KC-=!sI$!#JK$9!t/%!sV+:!#=w$cf=!sD%!#Jr%!sa$5c!u@%9Q5bf:!#U[5!s+S!#V3<U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$If0Q4yQ4s!$j-$p,1jQ1@Q1EQ1kQ1eQ1hf?!#Hl%dQ1ff@fBf2f3f4f5f6fMfNfWfvfzOG!#Mj2Af?O2!#mT4>!#Ip%fA!#Mr%]2H!#Wq$]i2^2H!#`B$^i2_2H!#Nf$_!s+$N!s+$O!s+$P!s+$Q!s+$!#Mx'`!#Mx$!#r+$`!s+$!s~%!#Mt4>Q38!#Mt-!{i6!#E|$!#IT+}Q4SO3S5e!#jE1!#U$6!#D\-5O2S5f!#jG-S5gO!#a4`!#9/-4eQ!#8q$h!#59f5!#`X$Y!#6,gYQ3Pg01@!s4%!#jD'qO2O3S5i!t2&S5j!t5+!#9^W!v'$!su-k!#Aq:7O6!#ad$!#7CT!#7;$!#6-<9Q58!#a@%!#3I-5!#35$4!~o%5Q1nf4!uw%!~w'4lQ1nf5!s;$S5lO2f8!~z:!~PC!#ac$!#tU%6O!#ae$m!s6&4f6fAfWfiO!#{,$6!{y050!#K[$O4O4!|-$DQ4L!#a]&df3!#tk,2!s7'3S5meS5nQ5m!#u@/I!sS1!s:+3S5oeS5pQ5o!#u@2J!sJ%3S5q!sa+5Q5qO3S5reS5sQ5r!$$`/3;!#We%S5t!#8i%!|u$u!#XN/!#VR&v!#XN2wQ4p!#Wm'xQ!#X;'7!#X;,vO2Q1>!sj+y!#cB,5zQ4u!s@$Q5AO3S5{!#X-,yO!#X-$y!#z`&5|!#X1%8!sq&}eS5~Q5}!#<e>!#4'0g00_I!s-%`!#ZJ%O2!#Vn,H!#kM$!#Vm&E!#4a,!#Vm-!#5%2!#X'/!#xu'!#X4-!#TP-!#Sm>j!v\$O2f4Q!#Se&!s9$6O2S60O4f1Q!#5JF!#K']TO!#ML@:O6S61!#5#E!th:Y!thVw!#Q<0!#K?I!#G0%HO2!#KG23wQ54O3Q5T!#KGj!v[%!#8<h!wO&4!#9|g5!#I'r!#LX~!#ux+5[!#Mn$!#LcI!#LX$!#Jn'!tkF]!#;pe4!#Mp&Q!#~i&!#K|^!#;_,V!s+$W!s+$X!#JyE!#IL&7!#;;$Q5>Q!#I:0f8Q1?Q4af9!#I&,5uQ5;!#<M%4f5O2S62f9!#<O$9f5O!#H{,8!#SH$63f:!sF%;f8!#=3+Q1?f9!$#t%:O!$#t&!s<&N!#=9,5^Q1?f:!sQ&;O2O2S64!sm+6!#kQ$!t%%!#I@~!#I@'If!#M4$>f:!#9J$6!#l;%65f:!#I+&!$%K+Q1h!sO&f;f2f3f5f?fBfCfQ!#<f$!$9s$!#I/,:Q1hf9!t%&6O2!$6A-!vH$e!sX$!#HM/!s+$!#H=$?!#?B-i2a6heq_s!$&Z$aQ46Q4EQ4KQ!#>y$!#>O$!#=y$5:Q5=!#oI%5xQ5zQ5{Q5|Q5~Q5}!#m'I!#<DD!#iRS!#ht0!#;R;4cf2Q60O4S67!#Iz'!#Ip$!#g415K!#g&|!#_-$!#bu3!#<JW!sr%!#8m+61!#bU~!#d&-!u+B!#={9;!$+lCY!t50!#`Oi!#]A'S6!sub]!#:I/S69!#:Lv!#OI$!#<K,!sS@Z!#:n/O7S6:!tcDi!#=G`!#R5&4\!#<<%g!y,3!#;C]!sr+!$2X&!#;Azi2b4__p!#_P$b!#4HA1:f7!#^J-8f4O2f9!#^J18!sF$f;Q1:f5f9!#^B,!$%_$!sF$9f8f!$u[&9Q63!#;b&:!#;B27f8O2S6;!$4909!$49'!#8Y&NO2Q5^!sx,;!sM$f:O2S6<!#;L+<!$4T,7!#;QS!#;KU!s+$bf0Q29Q4yQ1B!#;@&!$5<%Q1hf!$#L$S6=fAf4f5fHfIfWp+01Gp+01K!#;A4@Q5dO2!$J2-@!#;7+]!s+$^!s+$!#]&G!s+$!$P2-!#;[%!s+$!#;Q$FQ4J!#;Q5!$6V'3!$6V$6>eS6?Q6>Q5tQ5w!#;k%4p!#QW%!#Qz+8!#Qz+1h!#Q&&6@O2Q1>!s5+A!$'A08!#R%&!#Q~+6AO2Q1:Q6A!#Q~%!#Q{%!#>T&BeQ6B!#=%e!s%+!#=2X!#~p0!#QY>!#<|$Lf;!#}O,!$BQ-!#~P4!#=<$!#~F75N!sn05!s2-!#>+5M!#~0~!v]$LO2S6C!#P}/!#7%+!#5k?V!#Ps+5P!#u1Q!t~V6C!#@+l!sr%5V!#7w'!#>S8=!#a'$!#@D|6C!uDJ5X!wSD!su/!u+G!#?WD!#?&D!#=gD!#=E@!#v_$!#hLg!$KC$!#v_F!#=BoY!s+$Z!s+$[!#=T$!#=LH!s%'5_Q1:!#uD$!#=X&;f<!$>=$!#=X/;!#=X$?Q1:f=f<!#=X1l!#Q~+4O!#Q~,9!#gl$!#Q{'9!#=7&!#QP'!#hB-;!#te$9!sh+5^!sa&Q5c!#Q\~!#Q\1!#sv4!#=I3!#sv/!#=S%f@Q1ZQ1hf!#9p$fBf2f4f5fIfJfXp+01@!$TO$!$e,$!#su-Q6=O!$Bb2?!#sn'!sU$!#=Xd!#sR/!s+$!#=^$GQ4I!#=^5!#=J43;!#hI%!#<X$f6!$j9-6@!wc1Q4p!#=K%!#=x+9!#=x+!#TK$>!#=+'D!#=n09!#=n5D!#=n%D!#=n0!#VG&EeQ6EQ4p!s7&!tD,;!#?>/;!sd'1>!s2&S6F!tK1;!tK6F!tK&F!tK1<!sh&GeQ6G!#?;FQ57Q59f0Q1hf!u?%S6H!#yU%E!yM%FfK!$Ht4EQ6HO!#z15C!t^&fE!yA$i2c3H!%@d%ci2d2H!#pC$di2e2H!xv%!yf_Si2f!#zJ$!$If$fi2g!s6%!$J&$g!s+$!z$;HQ38!#Y3<!$qK+!#4h8!#lr45e!#l\3!#B#167!#l/I!#N?Fe!#8wgV!$oF$V6!uJ$Qg01VYQ1`!u3$5]O3S6I!#iQl!#gi$6I!srJ!#znD!#zA<8!#zA+!#;'e!#eV:9Q58f!#cH+2Df6!#zD+6!s9&7!#9J%f6Q5l!#9C'62Q1nf6!#zc%f:!#9C?!#9'H!#zW/9O2Q2!#8\$!#zZ%Q6@f9f@fKfSfmO!$vX$!$v|:!|<1!#zu-O4i2h2!$S5%hi2i2!$f<%ii2j2!#b|%ji2k1!s1%kQ18Q1zQ3bQ2!|8$10O2S6Jg01A0S6K!vi'JQ1KO4Q3bQ6JQ!s=,RQ1T!s=6ZQ1^!s=6fQ1j!s=6r!%{^&Q3CQ6J!#bb-S6LQ45!#|M%!}j%1zQ6LQ1dQ45O1S6M!$|V+D!%Fy&6NO3O2e!uQ&1{!si61{Q6MQ!sO&i2l2Z!#5^$li2m3Z8'!s3$mi2n2Z!w?%ni2o2S!#SO$oi2p2F!s2%pi2q2S!#XM$qi2r2S!$9:$r!%]0$n2!%#s$01012!s/$0!t7%Ci2s2R!s^%si2t2R!s^%t!s^+0!s^;u3_H!s_%ui2v2B!$;#$v!s_?0!s_$w2B!$;a$w!sR'1!sR<x2B!$<C$x!sR+1!sR;y3_H!u4%y!ul?!sS%z2B!$g{$z!sRE{3_H!s3%{!sSE|2B!v4%|!sRE}2_!#3S$}!wmE~2H!%V>$~i302H!|]$30i312P!w@$31i322P!vx$32!vxD332P!vx$33!tvD342P5!sR$4!wLD352P!vw$35!sRE62P3!sR$6!sRE72P!vv$37!sRE82P!xw$38!sR?!vv$393Hne!sS$9i3:2Hq!s2$:i3;3Hc'!s3$;i3<1!s>%<i3=1c!s1$=o").
Qed.

Lemma push_munch : munch ([(FSB, FSB + 0xb09000)] ++ [(shad FSB, shad (FSB + 0xb09000))] ++ [(l_ACEIL L, USTACK_TOP)]) m m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#%d<p%1p%2p%3p%4p'2g00kMg003hS10g004CS11g007=S12Q12g00gfg00i3S13p,2ΣO1O1S14g009eS15g001HS16g001fS17Q!s%$g002KS18!sS%9O1S1:O1S1;g00lkS1<p,1kO1O2O2S1=Q1;O2S1>Q12Q14Q16Q!sn'!s%7:O1!s$5S1?O2S1@O2S1AQ10Q11Q1@!u7%mK!s|$!tB+S1Bg000hS1C!sG%n[g00ok!uU$!sK$2O1S1Dp,1jO2S1Eg005;!sg,1S1FO2S1GO2S1HO2S1I!t@'2Q1H!u6$8!t7%J!uII!s%&g009@S1KQ!vP%LO1S1M!ud7!tS%NO2S1OO2S1P!tN'Og00=5!ue/Q1GO3S1QO2S1R!tu-Qg00:_!uK0SO2S1T!u$PQ1K!s/4!s5+!s8%!xr&UO1S1VO1S1W!uH;!s$3S1XO2S1YO2S1Z!u1%g00;kS1[Q14O1S1\Q1[Q1QO1S1]O2S1^!uW-]g008cS1_Q1S!yw&`O2S1a!sZ$YO1S1bO2S1c!s}%j>Q!{G0dg0118S1ep,3usp!v-4K!s+'!uV&fO1S1g!u3/hO2S1iO2S!y\%kO2S1lO2S1mO2S1nO2S1oO2S1pO2!u,$AQ1pg01W7g01XCS1qg017gS1rg0000S1sQ1sO2S1tg00F1S1uQ1tg01A0S1vQ!sD$!w~$YO4g00KQS1wQ1tO1S1xO3Q1qQ1tQ!sZ$Q!sU,\Q1bO4Q!sH%!sB2dg01EOS1y!sG&O3O3S1zp,1mp,2m'O3S1{f!u-&!u7$IQ1oQ!s:%!s1%0Q1PQ1n!s:&!s1%0Q1RQ1m!s:&!s1%0Q1ZQ1l!s:&!s1%0Q1^Q1k!s:&!s1%0Q1cQ1j!s:&cQ1jg0146g003NS1|g000NS1}!u5$!{>&g0030S1~O3S20Q1|Q!sE1!xE'!x3%21O3S22!sJ78O!sB$3O2S24O2S25g01X`g012i!sP-4Q1G!yG%O4S26Q!vN-Q1sg01Z3S27Q1zf0!xd$g006FS28!zv'4f1O2g004_S29f1Q1YO2O2O1Q10Q!sL,\f1O2Q!sG%b!sG7d!sG-y!sG%g015lS2:O2O2Q27Q26f2O2f!s\/4f3!s\%3!tF<4!sG%4!tF<!sG,!tF&Q!tA&!so25!sN%5!so<!sG,!so/!u0&6!u02\f7!sU%7!sv<8!sG%8!sv2!sL29!sL%9!sL/!tB&:!tB2df;!sS%;!sS/g015QS2;!sO-=f=!sO%=Q1>!tk7H!sG-J!sG%S2<!sJ1Q!sJ-T!sJ'=!sJ1]!sJ-a!sJ'>!sJ1i!sJ+!ze&!sM&?!v,$S2@O2S2AO2S2BO2g016HS2Cg016oS2Dg017GQ1r!{1%8GS2E!sK$8f!#67&2S2Fg01:4S2G!t6$Q1<Q2FO1S2H!s1$G!sK%Ig01;FS2JQ2EQ1sQ2D!sD$9g01;kQ2FQ2Hg00B[S2K!sE$HO2Q2G!sh'Q!s<%!sv+O<p,4HlenO4S2LQ2IQ2C!~J&2Ep,1kg00I1S2MO3S2N!s@3HRS2OQ2OQ2M!~d%PO3S2Q!sJ,!sB+3S2RO2S2SO2Q!~_$<MS2TQ2NQ2SQ20Q24Q!uH+!sd$O1Q1<!#3U$O1Q2EQ2Eg01=5!#3h'f1!sI$f0O1O3!sZ%f1f0O3g01=R!s1$2O3i201ypB0120i211x!s1$1S2U!tl$!#4+'!v4'!#@v'2VQ2MQ1~!s@'~O2O<Q2TQ2QQ2RQ22Q23!u$A!t03VQ2PQ2!t9'2!wB$!shT!vl%!#6U&!tk'!#Ak&O<O6O6p,2HkO4S2W!w0%>5S2X!#6d&1Q1~!u^0YQ2X!y}&Z!sE&2HO2S2[!s?$G!s[-!zA+\g00@b!#>['2]!sI'SO2!s1';!s1,`O2pB1000!s+%S2^g00@1Q1EQ1FO2S2_!sP'E!s[,F!s1,GO2S2`!si1ag00ASS2!tT-c!}b$!y4%;Q!#:V$dO1!s9'SQ12Q15!sB$`O2Q1C!sa,eO2O3!t%'fg00B4S2g!sF%Q2Kg00C5g00C[!}O&!uV%eO3S2h!~}'~Q2e!sE%2e!s}&iO2S2jg00DAS2kg00D]S2l!tE,meS2nQ2mQ2b!v',o!u=-F!u=&p!u=,E!u='FQ1_!s\,qO2!vG$!u=,rQ2g!sF,s!u-'F!#7`%`!s7$G!s7$!wf'S2tg01>Z!s],u!sL$!tU$!s]%!s4%G!wc&G!s?$S2v!sh,wg01?A!sh,xQ2p!u2&2q!uE$!sP'yg01?!tq-z!sP,1GQ1E!sP,{Q2kQ2l!sQ,|eS2}Q2|p-0p-0!sX$!s%/ug00FQS2~g00IPS30g00J<S31Q1sg00_I!s-%`2!yB%O2g00GiS3!s6$2OQ2PO1S33O2S34O3Q!s^$Q!sD&PO2S35!s4'MO2S36O3O3g00JeS37O2S38Q1uQ2~Q30Q!tB'f>S39!s1&gS3:!s1%gHS3;!#NU$2Q!t:/!t/+!#6=%2S3<O3S3=O3Q!t2%>!t2'!t;+>!s/48!sJO!s\G!snAwQ2~O1!#Fm$!s$Ag00L1S3?!sW$g00LQS3@!v1%LoS3AQ1sf2O2f1Q!s=$Q!sC'MMS3BQ1sO1f4Q!sM%5O2S3CO4f3Q!sA&O4O4g00MkS3D!s7$g00NIS3Eg00NmS3F!s;'OXS3Gg00P7S3HQ3Hg00PWS3IQ3EQ!sL&Q3GQ!sB$Q3Ig00Q[S3J!sB:R?S3K!tu%U6S3L!yr$UO2S3Mg00`[S3Ng00RjS3OQ!#9H%S3P!ty$T4S3QO7S3Rg00TTS3SQ3H!tq$V_S3T!t?7Q!tV9Q!tQ$Q3MQ3NQ!tR&gO2S3UO4Q3QO7g00WjS3V!sc7f7O6S3WO7O8Q!tQ&!v%:!s=<!tc@P!tc$M!tX&S3X!t4,!uZ:!tu98O6S3Y!t;BU!t;0!uJFg00XNS3Z!uOV!w-%!#Lz%2S3[g00SMS3\Q3P!tO&Q!t#X[Q3\Q!yF%2!t$$]!su+!s^K!#YH+3^!v',7!v'EQ7S3_!t39T!vB\8O2S3`g00WCS3a!s<'K!tq+b!uVIbQ!|[$UYS3c!s7$`!ud'XO2S3dO3!ua,6!ua,!uEn!tE&g00V<S3e!s4$!tP%;O2S3fQ3[O3O3S3gQ3aQ!uNO!t&'gQ3f!u>0O8!s$%g00Y2!sl,IO2S3hg00YTf0f2!#@=$ZFS3ig00ZfS3jO2Q1}Q!s6$[Ff0f2O2Q3jO3dg00\!#;J$~f1O3O4S3ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__p!sl%:i2;4__p!sl%;!#=z8!#Sq$~O2S3l!#@#$f4f5O2f6!#?q&!#A#$f4O2S3mQ10f8Q29f6f5!#@~+!#W{'!sr%3S3n!s9/2!#Jw%!sF%!#Wp&!#TA&11f3!#Sq,2f3!z<$O2O2g00\QS3o!t4'!#DO$2f4!#EV$!tQ%S3pf6!se%6Q12Q3p!yR$!t,$!sa'!s+>125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f!#Cq$v!#Cq$fN!#Yg-f4f5f?fJO;i2<7__arith!xE$<!#T2/M!tt%M!#T2'ei2=2H7!sQ$=i2>2H6!s2$>i2?2H5!s2$?i2@2H4!s2$@i2A2H3!s2$Ai2B2H2!s2$Bi2C2H1!s2$Ci2D2H0!s2$Di2E1H!s1$Ei2F6__sat9!s6$Fi2G7!s6$1!sR%Gi2H5cstr!sm%Hi2I!s5$!sD%Ii2J4cstr!s4$Ji2K3Hk!sA%Ki2L5Hlen!s5%LQ2;Q2<Q2BQ!#Rf%WQ25Q!#MP'2YQ2ZQ!#M+,2\Q2]Q2^Q2_Q2aQ2oQ2rQ2sQ2tQ2uQ2wQ2xQ2yQ2zQ2{Q2}Q2|Q2cQ2fQ2hQ2jQ2nQ2m!#F>:Q2!#Dk+!#D8+33O1S3qO2S3rQ!#D9,!sX5r!s/'4Q!#Et$!sP&t!sP'!s/+s!s/4t!#CO6S3uQ!#C5%!#Bq-!s+'!#Br%5Q3CO4f2!#Bh+!#CH+AQ1s!}C%v!#C10Q!#C+%!#?QRR!#>|C!#AXE[!#7>'!#A,_!#@XDY!#=HD!#@=PQ!#=3t7Q1fO1S3wO2S3x!#:VZxQ3dO3S3y!#<q7!#DfVc!s+-`Q3[O3S3zQ3^O3S3{!tu$!tH+!#<q$NO2O3S3|!u3+!tLe!t&+?O2O3!tC$z!t,4!wXnz!wEU{!#>j5O8Q3hQ3kpB212!#6s$!#7,$!#<u$!#<m$6!#=7$!#=/$!#=#$!#<w$!#<o>!#<e,2!#<e/!#<[,3!#<[00Q11f6!#i^,2f6!#C8%}!#;=/!#;u$Q12f3!sT$!#FB'Q12f7!xN%!#W#$2f8!wY$Q12!#>>$!#=2&Q12f5f6O2S3~!#iX,2Q3~!#^n,!#<ZI!#<`Y4!#<`%GQ1Bf7f8fJfafeO<!wG$!#<Q-H!#<Q,!#i<%e!sK$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#<4$I!s+$J!s+$K!s+$!#;5$=Q2A!#;5~!#;5HsQ!#9TG6!#9T=vf3!sT5AQ1s!xq$40O4!#9a~!#9aG!#LY'K!#{B,41O1O2S42!}r&S43Q3Y!#:%~!#S[:9O6!u=A42!#Tm044!#:D~!#:D6!#:1$[O!#RaJNQ!#9{s`Q3bO3S45!tY$y!#9Wg|!sr$`!#9D~`!vXT45!vX-S4!#9Gci2M4__x!s@%M!#9UD!#9X06O2f7!#9X19Q29f7!#9X7!#|z'!#9N7!#Nu%!#9A$X!#9A0NO2!#9h$!sp$5!#N_-f5f7!#9%rM!#Ni;4Q1FQ1SfNQ1Q!#92%Yf]O!#8_$!#92-Q!#92,T!#92~!#922>Q2@!#92Y!#8f2!#9DF!y=<!s%9!#MY9!s%A3qO1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=!$3j%4>O1S4?O2Q39!t1$:!s+$;!#]a&4@!tD&4=O2O3S4A!#ND&4B!tm&!s/~!s/'!ux24:O2S4C!u%&!tq,8O2S4D!#P7+4E!so'E!t2=E!s/E!tM39O2S4F!s:1!t>$G!#Q^/4H!sf3!s[,rQ3<O3S4I!sS+J!t_F!sw4!ux+4CO3S4KQ4D!sw+L!s\'J!s/XL!s/4H!s/4!sJ5!t:b!t$+!u{>J!sSO!x1:2OQ4?O1O2Q!{7-M!s['M!sv=M!s/~!s/3!xn=!yCP!xw~!xw~!xw{!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb<!tp~!tp~!tp~!tpP!$0GL!s$~!s$~!s$~!s$~!s$~!s$T!#_E>!#^u/=!#^u%=O2O4f4!#_R,2!sV1!sL$9O2S4Nf=!sM-=!sG0;O2!sD/O4!#`C-!su48O2S4O!su05Q40!$7C$!sT4:O2S4P!tK><O2f7!tK1!#a:\!#`pB!$1b,S4Q!#Zd+!#_9B\!#\I&!#aV$WO2S4R!s4'!v~$SO3S4T!#Z,&!#aOZ!tbK!#rj'3w!#Q~$U!uR0!#bw\!#dsC43!vLEa!tX-!#dS~!#dS9?O6Q!#c~I!#d=O4Q!#b}-!u{@T!yI-!$3=$MQ4UO3Q42!$2L+!tmE!#a|VPQ!$6q/V!y6%V!#b4'!vR9@O6!#dPE!#gdP!tu@f!zo16!{^PK!$Gt'!w+2fQ3bO3Q4V!w+O!$=JV!|~1!sj_!$>'I!sS%!$=s-S4W!uQD!$#dsMO2S4X!#lQT!w~+L!zN%Y!#i/,!u<C!u^F!}C@5Q3aQ!t@+!sraX!#lu9!}ws4S!v|H4S!$,h1!t`+!#l{-!s$3!$#T]Mi2N4__x!s@%Ni2O4__x!sH%Oi2P4__x!sP%Pi2Q5__x10!s5$Qi2R!s5$!$>=$Ri2S!s5$!$>>$Si2T!s5$!$?,$T!#n9G!s%9}Q1sf4Q1~!$=m'7Q12f;f4!$Y-+!s?&5!sL/>!$>[$4Z!sI&!#mg$!$X`'f7f9O2Q11f9!$a^$!$?g07!sN$fAQ29f:f8!#oU-!t+$8!t9%!#oJ+!$XP$2f?f8O2!$[4$f9fAO2f;!tv/!$\d%f@O2fCO2Q2d!sj2f>!$^0'f9O2fB!sd/!$@t&<!u_&!s6,!$A+,<!$A+0S4[!#pg%@!$l\'fA!#qX1|Q4Z!su,>!su/>!$A{21Q12f:f<!u8&11fCf;!$+0+~f?!t4%?f@!$+H+f=f>O2S4\Q29!uY$f=f?!#r7R!s+S!#rgHN!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!#s92iQ2`Q2qQ2eQ1DQ1bQ1\Q1SQ1G!$C1,Fp,1jQ1`fNQ1]f2f3f4f5f6f8f9f?fFfOfQfUp,2HjOL!}g$!#sh-]!#sh,a!#sh~!#sh2?Q2:!#sh~!#sh4!~`CuQ!#o;5<O2S4]Q4K!#j-'^!#TJ&^!sY:>O2!$B@,5O!#o`+_!sX:;O2S4`!#ot&GQ4I!s[-a!t>'a!tG3!s/,!t#5!#oh']O3Q4C!st+b!st4!s/Pb!s/4!tI4!u?,D!#rV0c!sk=!t[b!t$+!v85!s\5!sS>!s/5c!sn=!sS>!w'tc!t1=!vb~!vbX!tp~!tpd!#_1~!#_1~!#[%?40!#Zh8!#[:%:!sM'Pf:!#ZJ@AQ1sf7O2f:Q4N!#Z5,4Of5!s`1!#Y]v4S!#M11!#O>GU!#O1+4RQ3b!#N~N!tsZN!ts7T!sr\U!#O-K!#Xmi!#JcBN!#Jc-!uVB!#Uk8<!$>lB!$kF$!t5+!#St{!#PL$VO2S4d!#T#d!sj&!#T#H!sS&!#T#0e!#T#~!#T#741O2S4f!#T#ZLO2S4gO!#SzMe!#S-`fQ3ag01@M!tY$!$l#'hO2S4hO3S4iO!#T=e!$A%$!uO+!sra!#f_-:O2S4jQ4h!$U\%`!t0g!x,%4j!srK!#a4\!$VPN!}t-!t`,!z}m4i!zrU`!zg-!#Wht!#W`$!#WX$!#WP$!#WG$!#Vr%!#J~C3n!#RH%9!#R7$3!#Sx,!$X@$!#V3+5!#of$kQ11f:!#V665!#V6$=Q29f;f6O!$nt5:!#Tk1:!#St-:!$nq78!s~$4k!#Tb-4[!tS&ef6!}?$!#T:$7f=!#TS'=!s>$f8O2Q4\!#TN+<!#Pg$<f=!t1,Q1ef;!sU%!sE+;!#TLt!#T@`:!$H;$1D!#Sn0yp,2loQ1d!#Sy%fN!%C1$f2!$p:%BfOfPp,5Husp2p,4Huspp,3Hlo!#T+$!#R{$!#T+-i!#T+'!%C|-!#T/~!#T/%k!#v0&O4Q27Q!%Pr2=Q1>O4!s=4HQ1J!s=6QQ1T!s=6]Q1a!s=6i!%NF&!%Qt'O3O3f=O2e!%IH%=O2ei2U2_H!|j$Ui2V2X!#`p$V!%BY$n20010!s#$12!s/&!sF$Ei2W2X!#aS$W!sR'1!sR<X2X!#b6$X!sR+1!sR3i2Y2H!%Ca$Y!s+$1g01[AQ26Q1zO2ep,2MUO6i2Z2Hc!v~$Zi2[2P!#3C$[i2\2P!#3U$\!t_21!t_5]2P!#4/$]!u_+1!sR;^2P!#4a$^!u32!sR6_2P!#5;$_!sRE`2P!w3%`!sREa2P!w3%a!sREb2P!w3%b!sR?212Eo").
Qed.

Lemma dw_grant : forall i b gn a n, (i <> 5)%nat -> nth_error (startup_grants L) i = Some (b, gn) -> b <= a -> a + n <= b + gn ->
  disjoint_from (sm_W K FSB pos usp) a n.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#%NBp%1p%2p%3p%4p%5p'2g018GS10g0000S11Q!s%'g006FS12g000NS13Q10f4g00HRS14Q!s%-g00I1S15O1O1S16O1S17O1S18O1S19O3O1Q13g01\Ng017gS1:!t/%O2S1;O1S1<g01]0S1=Q1;g01]Ng00i3S1>p,2Σ!s}%?f5O3g01^d!sK%A0S1@!sn%f4f3O4O2O3g004CS1Af5f3O2Q1Ag007=S1B!sI$2Q1Bf6f5O2O2g01APg003hS1Cg004_S1Dg0030S1Eg00gfQ!tM0FO2S1GQ1CQ13!v:%0hS1HQ1Fg001HS1Ig001fS1JQ!s%Cg002KS1K!t#%LO1S1M!s2%NO1!s$/S1OO1S1PO2S1QQ1EO3S1R!tQ$Ag01BnS1SQ!tg%T!s<%Q1BQ1FQ1IQ!tUI9@S1U!s7'U!sF1U!s8'!tv&VO1S1W!s2%X!tv1!s$;S1YO2S1Zg00j>!vm1[O2S1\!uB'07ZS1]g00;kS1^Q1FO1S1_O2S1`!uO'^Q1ZO1S1aQ1Bg00:B!u\'!tm&b!s6$XO1S1cO2S1dQ1]O2S1eO2S1fQ!xR$3NS1g!st$ZQ1_!y6$Q1a!va$O2S1h!t:'eQ!tn%i!vq'[g01D>!yK$EOO2S1jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2!sv$GQ1qg011US1rg012ig00lkS1sp,1kO1!wv$H!uK%n[g00ok!vE$!sD$2O1S1tp,!t>%ug005;Q!s`'O1S1vO2S1wp,3uspO4S1xf7f6O3f0!tF%!tO$RQ1pQ1rQ1xf;f:!sC%!s:%CQ1TQ1o!sC&?f>!sC%!s:%CQ1\Q1n!sC&CfB!sC%!s:%CQ1`Q1m!sC&GfF!sC%!s:%CQ1fQ1l!sC&KfJ!sC%!s:%CQ1hQ1k!sC&OfN!sC%!s:%CQ1iQ1j!sC&SfR!sC%iQ1jg01_FQ1;Q1?fYQ!~X+XfWO4S1yfSO5g01_g!sI$yQ1?O3g01`>!vk'mp,2HAfYfXf0O6g01aM!zP,fYfXO3!tN$DQ1EfZ!x&&3!t4$HfZQ1PO2!}8$!|w+fZf!{D$z!yC$!s=$!yr%zg01b]S1{!#4/%1d2S1|fZO2O2!sJ+!}Z4!~H$}!|H,~!z]&S!s_%!s$%!v7&!t|$f0!t{&\!t{2]!t{7]f\O2S20!t{220Q!tv&Q1|f]!tq-20Q!tR-]!tR/!t:-^!t:7^f]O2S21!t:31!t:/^!t:/1!t:/^!ud2]f\!ud%!tC'`!tC7af`O2S22!tC32!tC/a!tC/2!tC/a!uU0!sx$bfaO2S23!sx33!sx/b!sx/3!sx/b!u;0af`!u;%!t%$dfcO!tx31BfefdO2S24!t//e!t//4!t//e!u#-!sh'ffeO2S25!sh/f!sh/5!sh/f!to-efd!to%!sq'hfgO!v[0h!sn-1BfifhO2S26!sw/iO!#<H$eHfkQ19!sU$g016oS27!s8&g01f0S28Q19fk!sx'27fl!sV%!s?%l!sN%JS29flfkQ1FQ1YO4f0Q27fm!sn'gWS2:!~>2nQ19!~|,mflO4S2;!s8+!sp'S2<f0fhg00B[S2=Q1<Q1=!#3d$Q19O3O2S2>O:i202HlpB0120f0O1!tm&mO2Q!tH3Q19fnQ2<Q2;g01hfQ27!s9$O2!}]$IQ1VO1S2?Q1sfnO1!u7$;FS2@Q10Q11!sU$sQ1Dg01;kS2AQ19Q2?Q2=!sC$?O2S2Bfn!sd&!s=&!sq'S2CO<g016HS2D!tr&!tG$AQ!t?-S2EQ!t=,8!t=$Ag01iQS2F!t='!t2/CO<f0O4Q2EQ2DQ12!}8$0fo!v@$S2GO1!s;'!tY$oO!tw$3S2HO1S2Ig01j3S2JQ2GQ2H!tI,!sl$O1!tN$3Q11O1!s?$0g01=5!su,!s>$sf0O1O3!tH&1f0O3g01=R!s1$2O3i211y!wf$1i221x!s1$2S2Kfo!ta+=!tn,O2S2L!ua+O<O3fjO4Q2IQ2DQ27g017GQ!#Et%0!wi$8f!#@C&2S2Mg01:4S2N!xC&sQ2MO1S2O!s1$N!sK%PQ!xB4Q2AQ2MQ2O!x='OO2Q2N!s\'!tq+!sj&O<p,4HlenO4S2QQ2P!wE$g!u{%p,1kQ15O3S2R!s;26O3S2S!s8/4Q15O1O3S2TO2S2U!}v&!w%&!#?g&EO3S2V!s@7bO3S2W!s=4I!#BT$3S2XO2S2YO2S2Zg01<MS2[Q2RQ2UQ2VQ2Y!xc@2K!ts%!s}'!u|'!#@l%2S2\Q15Q1E!s@'EO2O<Q2[Q2SQ2TQ2WQ2X!t0Q\Q16Q1b!sw'b!sw%!shR!vs%!u|'!sr'!v2&2O<O6O6p,2HkO4S2]Q!v8$>5S2^frO1Q1AQ1EQ1sfrO1O2Q2^!vs'!s>&!ut,_Q2^!yw&`!sE&2OO2S2a!s?$N!s[-!z;+bg00@1S2cQ1FQ1PO2S2d!sL'F!#7M%E!s?&e!s4'QO2S2fpB1000!s+%S2gQ2cfv!#<W%AQ1EfvO2Q!sZ,Hfx!sC$O2!s^/g01FaQ1bQ1cO2S2h!#@0$!w/$!s_'c!|J&EQ1d!sc1S2i!sK'bO2S2jg015lS2kg01GI!s|%f1O3pB0000i232Ha!~N$3S2lQ2jQ2k!sf'!t$/!sF$mg00@bg00:_!#Gf-2n!x#$!w&$oO2S2p!w/'n!u$+2o!s1'g008cS2qQ2n!s<$S2r!u83sQ2cQ1uQ1vO2S2t!t^'u!uv,v!s1,wO2S2u!sg1vg00ASS2w!t3,x!#6d+2o!}d$O1!s6'n!#JW$9eS2yQ2oQ2rO2Q1H!sc,zO2O3!t''{g00B4S2|!sF%Q2=g00C5g00C[O2S2}!w`&2oO2eO3S2~!#AD&EQ2z!x#%2z!sE$O2S30g00DAS31g00D]S32!tE+33eS34Q33Q2w!v,+35!#8},v!#3}$36!uB+1uQ1BQ2yQ1vQ2q!s\,7O2!vI$!u=+38Q2|!sF,9!ye'!vx$CQ2u!s7$w!s7$!wf'S3:g01>Z!s],;!sL$!tU$!#Ay$!s4%w!we&w!#3u$!se+<g01?A!se,=Q36!u/&37!uB$!sP'>g01?g!sP,?!sP,1wQ1u!sP,@Q31Q32!sQ,AeS3BQ3AQ2wp+0!}_&!vS-P!xl&S3!#HQ%p+01F!vU'PQ2q!s7&!}O$Q1H!s5,S3D!va,Q2|!s@'Q!xc+1PO2eS3!#G{,EQ3D!xc%3D!sz'!u$$p+01G!s}&FeQ3F!xU$!t7'GQ!tm'Q!tk1Q!ti-Q!x?/H!x?$!t]$3!y+$I!x7$f!th$Q!sZ&S3J!vN'!t8'KeS3LQ3K!#Z-$KQS3Mg00FQS3NO1g00L1S3OQ!s3'oS3PQ11f1O2g00MkS3QQ11!sB$NIS3Rg00NmS3S!s;'OXS3Tg00P7S3UQ3Ug00PWS3Vg00Q7S3WQ!sQ&Q3TQ!sG$Q!sB%[S3X!sB:R?S3Y!t|%U6S3Z!vB$KO2S3[g00SMS3\g00RjS3]Q!#C}&3^O4g00T4S3_O7O6g00TTS3`Q3UO1Q3R!t97Q!tP9Q!tK$Q3^g00WCS3aQ3[O4Q3_O7Q!sw+!s`D`[S3b!s`,O8O8g00Y2!s^,VO2S3cg00YTf0f2!#3n$ZFS3dg00ZfS3eO!{:$!s6$[Ff0f!yq$eO!s7$\2!v5$Ef1O3O4S3fi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127!#=o&1f0Q2?O3g00\QS3g!{p&1AQ2?f1!#52%?f!#:o1pB1127f0Q1sp+01MO1fLfMO3i287__arith!tC$8!se%!sM&LO1O2ei293H15!sF$9i2:3H14!s3$:i2;3H13!s3$;i2<3H12!s3$<i2=3H11!s3$=i2>3H10!s3$>i2?2H9!s2$?i2@2H8!s2$@i2A2H7!s2$Ai2B2H6!s2$Bi2C2H!tK%Ci2D2H!tJ%Di2E2H!tI%Ei2F2H!t-%Fi2G1H!s1$Gi2H7__sat!tJ&Hi2I!s7&!th%Ii2J!s7&!u-%Ji2K!s7&!t%%Ki2L!s7&!tF%Li2M!s7&!tc%Mi2N5cstr!sh%Ni2O!s5$!t0%Oi2P!s5$!tP%Pi2Q4cstr!s4$Qi2R3Hk!sA%Ri2S5Hlen!s5%Si2T3Hi!s3%Ti2U3Hl!s3%UO4Q2>fhO:Q29g01j\S3h!y4$1Q2<O3g01k9S3i!s9-Q!sG,;O3Q!sB,;O3O4Q!#N&'!#>`%!#N&$!#K,$3j!#N&4Q!#M}-!#Kf+LO<f1O4Q3j!#M}/p!#M}$3k!#M}1p!#M}&3lO1S3mQ2JQ3kQ3l!#FGAfp!sd+=!sq,O2!#L}0kO4Q3mQ!#K=%]Q2ZQ2^fs!#F7-s!#F702_Q2`Q!#Ek,2bQ2dQ!#Dp$w!#Dp-w!#Dp1y!#Dp5Q2hQ2iQ2lQ2mQ2pQ2sQ2tQ2vQ2xQ2{Q2~Q30Q!#?A$35Q38Q39Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q!#<7-!#8~$Q!#;|-G!#;|2G!#;|0!#:}&n!#;|3G!#:E&!#;m,!#U<%3n!#;m3H!sn&oeQ3oQ3GQ3HQ3IQ3JQ!#:X&!s%&3MQ3NO1Q!#:O,QS3p!sA$PQ11f2O2f!s2'3O2O4Q!#:^%!#8R9g00XNS3q!#8nSg00UYS3r!tI$!#:A$U!#LK%S3sQ!#:9$1YO2S3tO3S3uQ!#9?-S3v!#9:A!t#%[!t&'!#l1%2O3S3w!sq$s!sq+x!#:7-!u@:xQ3vO7S3yO8Q3cQ3!#8u%!s+$!#3q$6!#8X$i2V4__x2!s4$Vi2W4__x3!s4$W!wN,!#]v'2!uZ$f0!z}&Bf0f1O2f2!#^D0!w^%3!sK+3!s\%1!{>0127!s+$V!s+$Wf0Q1Fp+01Lp+01MfNO!t|%8!s}+!sC+KO2!#Nw+Z!#9R$2O2e!sV$!#8\$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#8W$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$UQ29fnfm!#_c&ei2X1X!sA$X!#_B+n20010!s#$211000!s'$i2Y1o!sQ$YQ29fjfi!sl'g01kVfifh!#64/l!#64%z!#641l!#64'{O1S3|Q2JQ3zQ3{!#64Bl!sd+=!sq,!#642gO4S3}Q3|!#672o!#67-!#8h%~!#6:Is!#3A$4!#g[$Efs!#6=1u!#6=5S41!#6@wB!tZ&!#6C0C!#6C2C!#6C0!s5%S43!#Ic,44!#6F%C!#Ie'45!#6I+4!|Y$DQ43!#Im&46!#6L+!#KM$S47eS48Q47!#6O>!s%7g00F1S49Q3Ng00IPS4:g00J<S4;!sD%GiS4<!sR$!$$l'9O1S4=O1S4>O1S4?O2S4@Q!sW$Q!sR&8O2!s1'5O2S4AO3S4BO3S4Cg00JeS4DO2S4EQ!tH$Q4:!se1!$&&/Q4?O1S4FO1O1S4GO1S4HO1S4IO2S4Jg00f>S4!#L`%fg!s-%gH!#7F&4L!s{&4FO2S4MO3S4NO3Q4DO2!tL94HO2S4O!s:1GO2S4P!tt17O2S4Q!s4'6O2O3O3!t%&S4R!t+'E!s/4R!um<4IO1S4SO2Q!ts4!vJ5!w:29!w:,!#cl%2O3S4T!t`+U!t`F!u+>U!s/4!sJY!t:>U!s8?!#>N%!w'%!s$Y!#?2&Q!#?,%!s+;PQ11f:O2S4Vf:g00MMS4WQ11O1O4f:Q!s2,4!sR&6O2S4XO4f2!si&!sI&f:!s65!sW$9O2S4YO4O4O4f!tL1!sQ'5!s627!sa&8O2S4Z!s_$3!tY,!#A4C!#RwX!#?x$VO2S4[Q3\!#@z&EO2S4\!#?|&4]!#S3I!#@n'U!s%'!$-&$4^O1S4_!}g%`!t6$!#BK1JQ!sJ%a!sJ%b!sA'LO2S4cO3S4d!#T+'Q!#UaB!s=9!u<RNO2S4eQ3\Q!v#+!tI\!t>@4[Q3b!t3,!t1'g00V_S4f!sw\`!sw+!sS@`Q3a!uY-!u[{\!tb$!#Ys3!uVX\!u%$!uVM!tG-!uV_W!ym:O6!yoI4d!{`+g00V<S4g!wu&4eO3Q4`O3!z#M!#LTT!}&1!$:Q'!}X&h!}/%i!}J,4hO1S4jO2S4kO3S4l!#Kq/!t9Bu!wi$i!w<+Q!#`M^!yS&i!yS3!sr]!u=-!#b5^w!u\$l!tfhiQ!#b|8!#4{9!|F]c!|FIc!|F2!t`,yO8!s$7!#QB@!#Q:$!#Q2$i2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x!s\%\i2]4__x!sd%]i2^4__x8!s4$^i2_4__x9!s4$_i2`5__x10!s5$`!{&$!s%>3Q11f4!$5h%!s3$9Q1Bf8f4!#XM,!s?%5!#qo$4m!s6&;!#oc,Q1Df6!#p`,f7f;O2Q1A!sL%!#Kr'!#n0$f7O!$6+'Ef<O2Q1Df<f8!sN/!t1$8!tg%!#f2+!#O;$B!sS%!#KJ$f9f>O2f=!t~/!#TR&:f;O2!t<%!s6$7!#TR$:!#Kp$!tY$;!s0+9O2S4n!sP&8!s5%oQ1Bf=f>!sW%Af>f9!u1/=!u1%!sG+!tF';f<!ta%!s6&=!tF%;!#LE$p!#h61!s+Y!#VY1!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`f0Q37Q1wQ1tp+0!#Nn$IQ1vp,1j!#WE%!s'$Gf8f9f:f;f<fMf[f}p+0!#WG$Cp,2HjO!#V<$!#Wb0!s`$EO2S4q!#We1F!#We~!#WesQ!#U';!#TtH40Q!#T?s42Q44Q45Q46Q!#Rc9p-0!~PC!s%$!#K3%!#QE94S!$Dz%4rO2Q4K!sI$LQ4JO3S4s!#M~'t!sm'!s/b!tT+!#QB'MQ4TO!#Pq+u!sP4PQ4C!sE+v!sE7!#R3->O2!sw1w!sX'!s/5!t[8B!sb-x!sP'!s/+v!s/4!sJ5!t@>!s\+!u]5!#S5'!$2Q$!wB-y!sR'!s/bu!tT4!tx>!uq~!uq'!t^~!t^~!t^~!t^~!t^~!t^T!sn~!snQ!#Yte!s$~!s$|!#[x8PQ11f4O2!#[5'!#ZH0<Q4VO4f6Q!#ZE%!#Z~P<O2!#Z{%!t&9!sL%;O2O4f<Q!#\3&!#[D|4hO2S4z!#X8/S4{!#X{OUQ4j!#PO$|!#Z|3J!sB&Q4[O3S4}!#RBL!#Li9!tiJ4b!#Z[~!#Z[&z!#Z[7!#N^X!sr%|!#N^H|!#ZV~!#ZV2z!uVIg00WjS4~!sB7f>O6!uIE!t:-!#ZIu{!#ZIK}!{,,!#ZD%zQ4bO3Q4|!#ZD~!#ZD'4k!}T'aO2O3S50Q3a!s9'_O2S51!y=H!st%51Q3tO3S52!yK$k!#U'5!u7m!ty&!#go$!$pfG!#gV,!s2/!s%:4_O!$pJ853!s?9!sK14!$+x$!vXE!u7P!u@5!s%J}!u&E!s$AS55O!xET!~QF!st'S56!y<x2!#b,M4cQ3aQ!{Y+!uWc!st$!#e^%1V6!x\-bO2g01VYQ1XO1O3!xs]!zJI7O2S58!#3W'!uL`58!vo2!xqd!#3i,!sr^!#dS$50!tfhk!#dS~!#dS-[!zVI[!#:P1S59!tc,!$6}<!z\F!#no-!s$?!#eLL!#eD$!#e<$!#e4$!#e+$!#d|$!#dt$!#dk$i2a5__x1!$J/$ai2b!s5$!$8V$bi2c4__p!sC%c!#YpK!#dm,Bf:f5!#e>36!#ed-=!#e;17!#e;-8!#bA%!sL%!#e;28!sN$f@Q1D!#c>$!#e319!#e3:!#ck%BQ2yf:f@O2f?!ts-4p!#cn+<f=O2S5:Q54!#`y$55f<!#e3,=!#dC-@!#eS'Q1Af;f@!#e'&<Q1BQ1dQ57!s8&Q57!#g<%Q1EfC!s:&:Q1BfBfC!s]'C!t,%!#eb&B!sW$!sG,!tE'?!u8$A!sZ%B!uA$2!#eQa!#eoy!s+$a!s+$b!s+$cf0Q2u!#f+'!#es%!#f/1aQ1_!#f29Of[fefifm!#f:4!#d?$!#f:&4q!%-T,!#f'~!#f'y!u<%26!u<-!$yH$e!#f@1!$<+Fq!$K@-q!$<%1s!$K@M!~q?!#Vn%!$6P1=O2!s7'QQ4AO!#bT&!#W<+!$1P=!#S@&8!#S@%7O2!$0w$!s4$5!s4$!sX94Q4Z!#T7,4Xf8!$0?-O!#S{D!#HID!#Rc%WO2S5;Q4iO3S5<!#=@s;!srJ!#CRE!#=bE<!t<K!#;SF!#P<9:O6!#;A-!#;,o!#:S@AQ1Bf5f6O2S5=f!#7{+6O2Q!#u~'3f4O2Q4o!#70-7!#70$7!#ww$!}S&5=f7!#uj$!#6?ucf0Q1A!%:'$fuO2Q1Ffvfw!#5z'[ftfufBfJflfp!#5W$!#4g$!$^I$!#47F!#41;O5i2d2A!s@%di2e2G!#}Y$ei2f2G!#}s$f!%#]$!$Kp,12!s/&!sF$Gi2g2G!$Pa$g!sREh2G!#?k$h!sR+1!sR;i2G!#@1$i!sR?!$`L$j3Hin!s3$ji2k2B!$#:$ki2l2B!$#T$l!tkEm2B!zG%m!sR'1!sR<n2B!zy%n!sR+!u?<o2B!vw%o!ukEp2B!w?%p!sREq2B!w?%q!sREr2B!w?%r!sREs2B!w?%s!w?Et2H!s~%ti2u2H!s^%ui2v2Hn!s2$vi2w2Hi!s2$wi2x1!s=%xi2y1!$zj$yi2z2g!s=%zi2{1b!s1${i2|1!s^%|o").
Qed.

Lemma push_fs_rep : fs_rep (fs_push Σ k g' f) m'.
Proof.
  pose proof push_cls as Hc. pose proof push_pos as Hp. pose proof push_flags_ok as (Hfl & _).
  pose proof push_bounds as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & _ & HFw & _).
  pose proof (ART_fs Σ m HA) as FS.
  destruct FS as (F1 & _ & _ & _ & FT & (dtvbeg & Hdb & TG) & (tb & te & TT) & FB).

  assert (CLSo : forall c, (c = 0 \/ c = 2 \/ c = 1)%nat -> c <> k -> fs_cls_rep FSB (Z.of_nat c) (fs_of Σ c) m').
  { intros c Hcc Hne. pose proof (fs_rep_cls Σ m c (ART_fs Σ m HA) Hcc) as X.
    assert (Hc2 : Z.of_nat c = 0 \/ Z.of_nat c = 2 \/ Z.of_nat c = 1) by (destruct Hcc as [ -> | [ -> | -> ] ]; cbn; lia).
    assert (HcK : Z.of_nat c <> K) by lia.
    assert (Lc : Z.of_nat (length (fss_flags (fs_of Σ c))) = NF (Z.of_nat c)).
    { destruct HFw as (F0 & F2 & F4 & _).
      destruct Hcc as [ -> | [ -> | -> ] ]; [exact (proj1 (proj1 F0)) | exact (proj1 (proj1 F2)) | exact (proj1 (proj1 F4))]. }
    apply (fs_cls_rep_transport _ _ _ _ m m' X MU WM). split; [|split].
    - exact (dw_hint _ Hc2 HcK).
    - rewrite Lc. exact (dw_flags _ Hc2 HcK).
    - intros q Hq _. exact (dw_frame _ q Hc2 Hq (or_introl HcK)). }

  assert (CLSk : fs_cls_rep FSB K g' m') by (split; [exact P_hint | split; [exact P_flags | exact P_free]]).
  assert (DIMG : forall a n, a + n <= SEGTOP_A -> disjoint_from (sm_W K FSB pos usp) a n).
  { intros a n H. apply dw_gen; [lia | unfold SHB, SEGTOP_A in *; lia | lia]. }
  assert (T' : rw_cells asegs m' tpA [C8 (Z_to_bv 64 FSB)]).
  { apply (rw_cells_transport asegs _ m m' _ _ FT MU WM). apply DIMG. unfold tpA, SEGTOP_A. cbn. lia. }
  assert (TG' : tga_cells (l_DTV L) dtvbeg m').
  { unfold tga_cells, dtls_cells in *. destruct TG as (G1' & G2' & G3' & G4' & (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8)).
    repeat (split; [eapply (rw_cells_transport asegs _ m m'); [eassumption | exact MU | exact WM | apply DIMG;
                      unfold g_real_tls_get_addr, g_dtv_ptr, g_dtv1, g_got_common_flags, g_intercept_tls_get_addr, g_got_verbosity,
                        g_current_verbosity, g_tls_index, g_got_dtls_off, g_tls_dtls, SEGTOP_A; cbn; lia]|]).
    apply (rw_cells_transport asegs _ m m' _ _ D8 MU WM). cbn [cells_size csize Nat.add].
    apply (dw_grant 4%nat (l_DTV L) 4096); [lia | reflexivity | lia | lia]. }
  assert (TT' : ttls_cells (l_T L) m' tb te).
  { unfold ttls_cells in *. apply (rw_cells_transport asegs _ m m' _ _ TT MU WM). cbn [cells_size csize Nat.add].
    apply (dw_grant 2%nat (l_T L) 4096); [lia | reflexivity | lia | lia]. }

  assert (FB' : fs_busy L ((f, k) :: frames Σ) m').
  { apply Forall_cons.
    - exists pos. cbn [fst snd]. rewrite fs_size_fsz. split; [reflexivity|]. split; [exact P_wr|]. split; [exact P_sh | exact P_last].
    - apply Forall_forall. intros [f2 k2] Hin. destruct (proj1 (Forall_forall _ _) FB (f2, k2) Hin) as (q & Hq & Wq1 & Wq2 & Cq).
      destruct (busy_slot Σ m HA f2 k2 Hin) as (Hk2 & q' & Hq' & Hf2 & Hb2). cbn [fst snd] in *.
      exists q. split; [exact Hq|]. split; [exact (wr_at_wmono m m' _ _ Wq1 WM)|]. split; [exact (wr_at_wmono m m' _ _ Wq2 WM)|].
      apply (rw_cells_transport asegs _ m m' _ _ Cq MU WM). cbn [cells_size csize Nat.add].
      assert (Hc2 : Z.of_nat k2 = 0 \/ Z.of_nat k2 = 2 \/ Z.of_nat k2 = 1) by (destruct Hk2 as [ -> | [ -> | -> ] ]; cbn; lia).
      assert (Hne : Z.of_nat k2 <> K \/ q' <> pos).
      { destruct (Nat.eq_dec k2 k) as [->|Hne]; [right | left; lia]. intros ->.
        assert (Hpl : (Z.to_nat pos < length (fss_flags g))%nat) by (apply Nat2Z.inj_lt; rewrite Hfl, Z2Nat.id by lia; lia).
        rewrite (nth_indep_Z _ _ 0 1 Hpl) in Hb2. congruence. }
      destruct (dw_frame _ q' Hc2 Hq' Hne) as (D1 & _). rewrite <- Hf2 in D1. rewrite fs_size_fsz.
      assert (8 <= fsz (Z.of_nat k2)) by (unfold fsz; destruct Hc2 as [E|[E|E]]; rewrite E; cbn; lia).
      apply (dsj_sub _ f2 (fsz (Z.of_nat k2))); [exact D1 | lia | lia]. }
  unfold fs_rep. cbn [lay fs_push frames].
  destruct Hk as [E|[E|E]]; subst k; cbn [fs0 fs2 fs4 fs_push];
    (split; [exact P_const|]); (split; [first [exact CLSk | exact (CLSo 0%nat ltac:(lia) ltac:(lia))]|]);
    (split; [first [exact CLSk | exact (CLSo 2%nat ltac:(lia) ltac:(lia))]|]);
    (split; [first [exact CLSk | exact (CLSo 1%nat ltac:(lia) ltac:(lia))]|]);
    (split; [exact T'|]); (split; [exists dtvbeg; split; [exact Hdb | exact TG']|]); (split; [exists tb, te; exact TT' | exact FB']).
Qed.

Theorem push_art : ART_A (fs_push Σ k g' f) m'.
Proof.
  pose proof (ART_transport_but_fs _ Σ m m' HA push_munch WM
     (art_avoid_but_fs_app _ _ Σ (fsb_avoid Σ m HA) (art_avoid_but_fs_app _ _ Σ (fshad_avoid Σ m HA) (stack_avoid Σ m HA)))) as BF.
  exact (ART_of_but_fs _ m' push_wf BF push_fs_rep).
Qed.

Lemma push_pres : rt_pres (live Σ) (frames Σ) usp m m'.
Proof.
  intros a Ha. apply MU. set (x := bv_unsigned a) in *.
  pose proof push_pieces as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8). pose proof push_pos as Hp.
  pose proof push_bounds as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9). pose proof push_flags_ok as (Hfl & _).
  pose proof (art_avoid_client Σ m usp HA ltac:(unfold l_ACEIL in Hlo; unfold rtA_sp0; lia)) as (_ & _ & _ & _ & _ & _ & _ & AF & _).
  destruct AF as (_ & A0 & A2 & A4 & _).
  assert (AK : fs_cls_avoid (W_client Σ usp) FSB K g) by (destruct Hk as [ -> | [ -> | -> ] ]; assumption).
  destruct AK as (AK1 & AK2 & AK3). destruct (AK3 pos Hp Hfree) as (AK4 & AK5). rewrite Hfl in AK2.
  assert (STK : disjoint_from (W_client Σ usp) (usp - 208) 208).
  { apply avoid_client_intro; [lia | apply dsj_CS_out; right; unfold l_ACEIL, STACK_WIN, SEGTOP_A in *; lia | | |].
    - apply Forall_forall. intros [p n] Hin. destruct (rta_live_range Σ m p n HA Hin) as (_ & X & _). cbn [fst snd].
      unfold l_ACEIL, rtA_sp0 in *. lia.
    - apply Forall_forall. intros [f2 k2] Hin. destruct (rta_frames_range Σ m HA f2 k2 Hin) as (_ & X & _). cbn [fst snd].
      unfold l_ACEIL, rtA_sp0 in *. lia.
    - apply Forall_forall. intros [f2 k2] Hin. destruct (rta_frames_range Σ m HA f2 k2 Hin) as (X0 & X & _). cbn [fst snd].
      assert (shad (f2 + fs_size k2) <= 2 ^ 44 + SHB).
      { unfold shad. assert ((f2 + fs_size k2) / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; unfold l_ACEIL, rtA_sp0, STACK_WIN, USTACK_TOP in *; lia). lia. }
      right. unfold l_ACEIL, rtA_sp0 in *. lia. }
  pose proof (W_client_cover Σ usp x Ha) as NO.
  unfold sm_W. cbn [outside].
  split; [intros Hx; apply NO; apply (disjoint_outside _ _ _ _ AK1); lia|].
  split; [intros Hx; apply NO; apply (disjoint_outside _ _ _ _ AK2); unfold fl_base in *; lia|].
  split; [intros Hx; apply NO; apply (disjoint_outside _ _ _ _ AK4); lia|].
  split; [intros Hx; apply NO; apply (disjoint_outside _ _ _ _ AK5); lia|].
  split; [intros Hx; apply NO; apply (disjoint_outside _ _ _ _ STK); lia | exact I].
Qed.

Lemma push_f : 0 < f /\ f mod 64 = 0 /\ f + fs_size k < USTACK_TOP.
Proof using HA Hk.
  clear - HA Hk.
  pose proof push_bounds as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9). pose proof push_cls as Hc. pose proof push_pos as Hp.
  pose proof (frame_addr_range FSB K pos Hc Hp) as (R1 & R2). unfold kFakeStackSize in R2. rewrite fs_size_fsz.
  split; [lia|]. split; [|unfold STACK_WIN, USTACK_TOP in *; lia].
  apply Z.mod_divide; [lia|]. unfold frame_addr. apply Z.divide_add_r; [apply Z.divide_add_r; [apply Z.divide_add_r|]|].
  - apply Z.mod_divide in B2; [|lia]. apply (Z.divide_trans 64 4096); [exists 64; reflexivity | exact B2].
  - exists 576. reflexivity.
  - exists (K * 2 ^ 14). change (2 ^ 20) with (2 ^ 14 * 64). ring.
  - apply Z.divide_mul_r. unfold fsz. exists (2 ^ K). ring.
Qed.

Theorem push_post : ART_A (fs_push Σ k g' f) m' /\ rt_pres (live Σ) (frames Σ) usp m m'
  /\ wr_at asegs m' f (fs_size k - 8) /\ wr_at asegs m' (shad f) (fs_size k / 8).
Proof.
  pose proof push_cls as Hc. rewrite fs_size_fsz.
  assert (Z8 : 8 <= fsz K) by (unfold fsz; destruct Hc as [E|[E|E]]; rewrite E; cbn; lia).
  split; [exact push_art|]. split; [exact push_pres|]. split; [|exact P_sh].
  destruct P_wr as (W0 & W1 & W2). split; [lia|]. split; [lia|]. intros i Hi. apply W2. lia.
Qed.

End Push.

Lemma rw_cells_app_r : forall (m : mem) a cs1 cs2, rw_cells asegs m a (cs1 ++ cs2) -> rw_cells asegs m (a + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m a cs1 cs2 [[Hw Hb] W]. rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb as [_ Hb2].
  apply cells_wf_app in Hw as [Hw1 Hw2]. rewrite cells_bytes_length in Hb2 by exact Hw1.
  split; [split; [exact Hw2 | exact Hb2]|].
  rewrite cells_size_app, Nat2Z.inj_add in W. destruct W as (W0 & W1 & W2).
  split; [lia|]. split; [lia|]. intros i Hi. replace (a + Z.of_nat (cells_size cs1) + i) with (a + (Z.of_nat (cells_size cs1) + i)) by lia.
  apply W2. lia.
Qed.

Lemma rw_cells_wrat : forall (m : mem) A cs n, rw_cells asegs m A cs -> n <= Z.of_nat (cells_size cs) -> wr_at asegs m A n.
Proof. intros m A cs n [_ (H0 & H1 & H)] Hn. split; [lia|]. split; [lia|]. intros i Hi. apply H. lia. Qed.

Lemma rw_cells_last : forall (m : mem) a n1 j1 (x : word) n2 j2 (y : word) sz, Z.of_nat n1 + 8 + Z.of_nat n2 + 8 = sz ->
  rw_cells asegs m a [CB n1 j1; C8 x; CB n2 j2; C8 y] -> rw_cells asegs m (a + sz - 8) [C8 y].
Proof.
  intros m a n1 j1 x n2 j2 y sz Hsz H. pose proof (rw_cells_app_r m a [CB n1 j1; C8 x; CB n2 j2] [C8 y] H) as X.
  cbn [cells_size csize] in X. replace (a + sz - 8) with (a + Z.of_nat (n1 + (8 + (n2 + 0)))) by lia. exact X.
Qed.

Lemma sm_pre : forall Σ m k lo, ART_A Σ m -> (k = 0 \/ k = 2 \/ k = 1)%nat -> rtA_sp0 Σ - STACK_WIN <= lo ->
  fs_const (l_FSB (lay Σ)) m /\ fs_hint (l_FSB (lay Σ)) (Z.of_nat k) m (fss_hint (fs_of Σ k))
  /\ fs_flags (l_FSB (lay Σ)) (Z.of_nat k) m (fss_flags (fs_of Σ k)) /\ flags_ok (Z.of_nat k) (fss_flags (fs_of Σ k))
  /\ Z.of_nat (nbusy (fss_flags (fs_of Σ k))) <= 16 /\ 0 <= fss_hint (fs_of Σ k) < 2 ^ 61
  /\ fs_free_frames (l_FSB (lay Σ)) (Z.of_nat k) m (fss_flags (fs_of Σ k)) /\ rw_cells asegs m tpA [C8 (Z_to_bv 64 (l_FSB (lay Σ)))]
  /\ (exists dtvbeg, 0 < dtvbeg < 2 ^ 64 /\ tga_cells (l_DTV (lay Σ)) dtvbeg m) /\ thread_cells (l_TCX (lay Σ)) (l_T (lay Σ)) m
  /\ (exists tb te, ttls_cells (l_T (lay Σ)) m tb te) /\ m2s_cells m /\ FSB_ok2 (l_FSB (lay Σ)) /\ 0x10007fff8000 <= lo
  /\ l_FSB (lay Σ) + kFakeStackSize <= lo
  /\ 0 < l_DTV (lay Σ) /\ l_DTV (lay Σ) + 4096 <= lo /\ 0 < l_TCX (lay Σ) /\ l_TCX (lay Σ) + 0xa0 <= lo
  /\ 0 < l_T (lay Σ) /\ l_T (lay Σ) + 4096 <= lo.
Proof.
  intros Σ m k lo HA Hk Hlo.
  pose proof (ART_fs Σ m HA) as FS. destruct FS as (F1 & _ & _ & _ & FT & TG & TT & _).
  pose proof (fs_rep_cls Σ m k (ART_fs Σ m HA) Hk) as (CH & CF & CFr).
  pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & _ & HFw & _). destruct HFw as (F0 & F2 & F4 & _).
  assert (Wk : fs_cls_wf (Z.of_nat k) (fs_of Σ k)) by (destruct Hk as [ -> | [ -> | -> ] ]; assumption).
  destruct Wk as (OK & HH & NB).
  pose proof (ART_consts Σ m HA) as (_ & _ & TC & M2S & _).
  pose proof (fsb_grant Σ m HA) as (G1 & G2 & G3 & G4 & G5).
  pose proof (rta_sp0_win Σ m HA) as Hw. pose proof (rta_sp0_range Σ m HA) as Hr.
  pose proof (geo_grant Σ m HA (l_DTV (lay Σ)) 4096 ltac:(unfold startup_grants; do 4 right; left; reflexivity)) as (D1 & _ & D3 & _).
  pose proof (geo_grant Σ m HA (l_TCX (lay Σ)) 0x10000 ltac:(unfold startup_grants; do 3 right; left; reflexivity)) as (X1 & _ & X3 & _).
  pose proof (geo_grant Σ m HA (l_T (lay Σ)) 4096 ltac:(unfold startup_grants; do 2 right; left; reflexivity)) as (T1 & _ & T3 & _).
  unfold l_ACEIL, rtA_sp0 in *.
  split; [exact F1|]. split; [exact CH|]. split; [exact CF|]. split; [exact OK|]. split; [exact NB|]. split; [exact HH|].
  split; [exact CFr|]. split; [exact FT|]. split; [exact TG|]. split; [exact TC|]. split; [exact TT|]. split; [exact M2S|].
  split.
  { unfold FSB_ok2, kFakeStackSize, kHighShadowEnd. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A, STACK_WIN, USTACK_TOP in *.
    split; [lia|]. split; [lia|]. split; [lia | exact G2]. }
  unfold kFakeStackSize, STACK_WIN in *. split; [lia|]. split; [lia|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia | lia].
Qed.

Lemma sm_mat_stable : forall Σ PMc, mat_stable PMc -> mat_stable (fun mo => ARTM RTA Σ mo /\ PMc mo).
Proof. intros Σ PMc H. apply mat_stable_and; [exact (rta_mat_stable Σ) | exact H]. Qed.

Lemma sm_finish : forall (Σ : rtsA) PMc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (k : nat) (j lo : Z)
    (Pm : machine_state -> Prop) c1,
  ART_A Σ m -> (k = 0 \/ k = 2 \/ k = 1)%nat -> 0 <= j < NF (Z.of_nat k) ->
  nth (Z.to_nat ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))) (fss_flags (fs_of Σ k)) 1 = 0 ->
  1 <= credit Σ -> (length (frames Σ) < FRAMES_MAX)%nat ->
  rtA_sp0 Σ - STACK_WIN <= lo -> lo + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  AST SEGTOP_A (rtA_allow Σ) Pm (fun mo => ARTM RTA Σ mo /\ PMc mo) c1 ->
  (forall ms, Pm ms -> exists m',
     ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (Z_to_bv 64 (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k)))) fc m' ms
     /\ munch (sm_W (Z.of_nat k) (l_FSB (lay Σ)) ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k)) (bv_unsigned sp)) m m'
     /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
     /\ fs_hint (l_FSB (lay Σ)) (Z.of_nat k) m' (fss_hint (fs_of Σ k) + j + 1) /\ fs_const (l_FSB (lay Σ)) m'
     /\ fs_flags (l_FSB (lay Σ)) (Z.of_nat k) m'
          (upd (fss_flags (fs_of Σ k)) (Z.to_nat ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))) 1)
     /\ wr_at asegs m' (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))) (fsz (Z.of_nat k))
     /\ rw_cells asegs m' (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k)) + fsz (Z.of_nat k) - 8)
          [C8 (Z_to_bv 64 (fl_base (l_FSB (lay Σ)) (Z.of_nat k) + (fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k)))]
     /\ wr_at asegs m' (shad (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))))
          (fsz (Z.of_nat k) / 8)
     /\ fs_free_frames (l_FSB (lay Σ)) (Z.of_nat k) m'
          (upd (fss_flags (fs_of Σ k)) (Z.to_nat ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))) 1)) ->
  exists (Σ' : rts RTA) (f : Z),
       ASTA RTA Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 f) fc m' ms
         /\ rt_after RTA Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RTA Σ) (rt_frames RTA Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' f (fs_size k - 8) /\ wr_at asegs m' (shad f) (fs_size k / 8)) c1
       /\ rt_frames RTA Σ' = (f, k) :: rt_frames RTA Σ /\ rt_live RTA Σ' = rt_live RTA Σ /\ rt_sp0 RTA Σ' = rt_sp0 RTA Σ
       /\ rt_vsh RTA Σ' = rt_vsh RTA Σ
       /\ rt_credit RTA Σ' = rt_credit RTA Σ - 1 /\ 0 < f /\ f mod 64 = 0 /\ f + fs_size k < USTACK_TOP.
Proof.
  intros Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m k j lo Pm c1 HA Hk Hj Hfree Hcr Hlen LOW LOR SPT HAST HPm.
  set (FSB := l_FSB (lay Σ)) in *. set (pos := (fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k)) in *.
  set (f := frame_addr FSB (Z.of_nat k) pos) in *.
  set (g' := mkFs (fss_hint (fs_of Σ k) + j + 1) (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1)).
  set (usp := bv_unsigned sp) in *.
  assert (Hlo : l_ACEIL (lay Σ) <= lo) by (unfold l_ACEIL; unfold rtA_sp0 in LOW; lia).
  assert (Husp : lo + 208 <= usp) by (unfold RT_STACK in LOR; lia).
  assert (Husp2 : usp <= USTACK_TOP) by lia.
  exists (fs_push Σ k g' f), f.
  pose proof (push_f Σ m k j HA Hk) as (F1 & F2 & F3).
  split; [|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity | exact (conj F1 (conj F2 F3))]]]]]].
  unfold ASTA. change (rt_allow RTA (fs_push Σ k g' f)) with (rtA_allow Σ).
  eapply AST_conseq; [exact HAST| |intros mo Hmo; exact Hmo].
  intros ms HP. destruct (HPm ms HP) as (m' & RS & MU & WM & MI & ST' & P1 & P2 & P3 & P4 & P5 & P6 & P7).
  destruct (push_post Σ m m' k j usp lo HA Hk Hj Hfree Hcr Hlen Hlo Husp Husp2 MU WM P1 P2 P3 P4 P5 P6 P7) as (ART' & PRES & WR1 & WR2).
  exists m'. split; [exact RS|]. split; [split; [exact ART' | split; [exact MI | split; [exact WM | exact ST']]]|].
  split; [exact PRES|]. split; [exact WR1 | exact WR2].
Qed.

Theorem rta_stack_malloc_2 : stack_malloc_contract RTA 2.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    FDO MST Hk -> Hlen Hcr ART0 MI0 CALL.
  intros T cf Hc Hkont. cbn [ART rt_frames rt_live rt_sp0 rt_credit RTA] in *. unfold rtA_frames, rtA_live, rtA_sp0, rtA_credit in *.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  destruct (sm_pre Σ m 2%nat lo ART0 ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC & (tb & te & TT)
    & M2S & FSOK & HLO & FSL & HD & HDL & HX & HXL & HT & HTL).
  assert (W1 : evt asegs (sm2_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay Σ)) (fss_hint (fs_of Σ 2))
                            (fss_flags (fs_of Σ 2)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x602418) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 2) m)).
  { unfold entry_st.
    exact (stack_malloc_2_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay Σ)) (fss_hint (fs_of Σ 2)) (fss_flags (fs_of Σ 2)) (l_DTV (lay Σ)) dtvbeg (l_TCX (lay Σ)) (l_T (lay Σ)) lo tb te
      FC FH FL OK ltac:(lia) HH FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (sm_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm2_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : (jn < 4096)%nat /\ nth (Z.to_nat ((fss_hint (fs_of Σ 2) + Z.of_nat jn) mod 4096)) (fss_flags (fs_of Σ 2)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish Σ PMc ra sp gp (Z_to_bv 64 0x602418) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 2%nat (Z.of_nat jn) lo _ c1 ART0 ltac:(lia)
           ltac:(change (NF (Z.of_nat 2)) with 4096; lia) Hfree Hcr Hlen LOW LOR SPT Hc2).
  intros ms HP.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & junk1 & junk2 & -> & MU & WM & MI
    & ST' & _ & _ & PH & PC & PF & FR & SH & PFr).
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST'|]. split; [exact PH|]. split; [exact PC|]. split; [exact PF|].
  split; [exact (rw_cells_wrat m' _ _ _ FR (Z.le_refl _))|].
  split; [exact (rw_cells_last m' _ 24 junk1 sp 216 junk2 _ (fsz (Z.of_nat 2)) eq_refl FR)|].
  split; [exact (rw_cells_wrat m' _ _ _ SH (Z.le_refl _)) | exact PFr].
Qed.

Theorem rta_stack_malloc_1 : stack_malloc_contract RTA 1.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    FDO MST Hk -> Hlen Hcr ART0 MI0 CALL.
  intros T cf Hc Hkont. cbn [ART rt_frames rt_live rt_sp0 rt_credit RTA] in *. unfold rtA_frames, rtA_live, rtA_sp0, rtA_credit in *.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  destruct (sm_pre Σ m 1%nat lo ART0 ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC & (tb & te & TT)
    & M2S & FSOK & HLO & FSL & HD & HDL & HX & HXL & HT & HTL).
  assert (W1 : evt asegs (sm1_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay Σ)) (fss_hint (fs_of Σ 1))
                            (fss_flags (fs_of Σ 1)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x602418) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 1) m)).
  { unfold entry_st.
    exact (stack_malloc_1_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay Σ)) (fss_hint (fs_of Σ 1)) (fss_flags (fs_of Σ 1)) (l_DTV (lay Σ)) dtvbeg (l_TCX (lay Σ)) (l_T (lay Σ)) lo tb te
      FC FH FL OK ltac:(lia) HH FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (sm_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm1_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : (jn < Z.to_nat 8192)%nat /\ nth (Z.to_nat ((fss_hint (fs_of Σ 1) + Z.of_nat jn) mod 8192)) (fss_flags (fs_of Σ 1)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish Σ PMc ra sp gp (Z_to_bv 64 0x602418) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 1%nat (Z.of_nat jn) lo _ c1 ART0 ltac:(lia)
           ltac:(change (NF (Z.of_nat 1)) with 8192; lia) Hfree Hcr Hlen LOW LOR SPT Hc2).
  intros ms HP.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & junk1 & junk2 & -> & MU & WM & MI
    & ST' & _ & _ & PH & PC & PF & FR & SH & PFr).
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST'|]. split; [exact PH|]. split; [exact PC|]. split; [exact PF|].
  split; [exact (rw_cells_wrat m' _ _ _ FR (Z.le_refl _))|].
  split; [exact (rw_cells_last m' _ 24 junk1 sp 88 junk2 _ (fsz (Z.of_nat 1)) eq_refl FR)|].
  split; [exact (rw_cells_wrat m' _ _ _ SH (Z.le_refl _)) | exact PFr].
Qed.

Theorem rta_stack_malloc_0 : stack_malloc_contract RTA 0.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    FDO MST Hk -> Hlen Hcr ART0 MI0 CALL.
  intros T cf Hc Hkont. cbn [ART rt_frames rt_live rt_sp0 rt_credit RTA] in *. unfold rtA_frames, rtA_live, rtA_sp0, rtA_credit in *.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  destruct (sm_pre Σ m 0%nat lo ART0 ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC & (tb & te & TT)
    & M2S & FSOK & HLO & FSL & HD & HDL & HX & HXL & HT & HTL).
  assert (W1 : evt asegs (sm0_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay Σ)) (fss_hint (fs_of Σ 0))
                            (fss_flags (fs_of Σ 0)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x602418) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 0) m)).
  { unfold entry_st.
    exact (stack_malloc_0_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay Σ)) (fss_hint (fs_of Σ 0)) (fss_flags (fs_of Σ 0)) (l_DTV (lay Σ)) dtvbeg (l_TCX (lay Σ)) (l_T (lay Σ)) lo tb te
      FC FH FL OK ltac:(lia) HH FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (sm_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm0_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : Z.of_nat jn < 16384 /\ nth (Z.to_nat ((fss_hint (fs_of Σ 0) + Z.of_nat jn) mod 16384)) (fss_flags (fs_of Σ 0)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish Σ PMc ra sp gp (Z_to_bv 64 0x602418) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 0%nat (Z.of_nat jn) lo _ c1 ART0 ltac:(lia)
           ltac:(change (NF (Z.of_nat 0)) with 16384; lia) Hfree Hcr Hlen LOW LOR SPT Hc2).
  intros ms HP.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & junk1 & junk2 & -> & MU & WM & MI
    & ST' & _ & _ & PH & PC & PF & FR & SH & PFr).
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST'|]. split; [exact PH|]. split; [exact PC|]. split; [exact PF|].
  split; [exact (rw_cells_wrat m' _ _ _ FR (Z.le_refl _))|].
  split; [exact (rw_cells_last m' _ 24 junk1 sp 24 junk2 _ (fsz (Z.of_nat 0)) eq_refl FR)|].
  split; [exact (rw_cells_wrat m' _ _ _ SH (Z.le_refl _)) | exact PFr].
Qed.
