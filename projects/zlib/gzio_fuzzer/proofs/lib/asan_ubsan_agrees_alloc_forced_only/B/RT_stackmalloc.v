(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/RT_stackmalloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 30 of its 666 lines of code are new or changed and 30 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_stackmalloc.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 6 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc R_thread R_m2s RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep I_lkit RT_facts RT_release R_fs_ok R_fs0 R_fs2 R_fs1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_stackmalloc () := KReplay.lz_vm "#$&pI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z2le!sB<3addC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state5l_FSB!t'z3layK!vG?2!sD=8positive!sKI1!sKG3!u^pA6Shadow4sha!we{7l_ACEILC:!t,o>!t,%ckm!sC$4Push;push_pieces!z}83and!z~>3mul!sC<6of_nat!vCq9R_fs_defs7fl_bas!|O=6modulo!wkz8fss_hint!}Z{fs_of!v[{2NF!t%{:frame_addr!t1{3fsz!zR=div!sC=sub!tdo3Lib5Frame=disjoint_from!up{4sm_W!~v~!~v&8!~v$cl!~s92eq00!#81?!#7?,!#3S21!sy84True00C4!w~&9micromega;ZifyClasses7rew_iffC!si2Peano2lt!s>29Datatypes6lengthI!sF;4prod!#=X3!sF,3nat00!~Hz6!|?$s!t+uiface:FRAMES_MAX!#?m=t!w@B5mkre!#8934Znat5Nat2Z6inj_ltK!yF;!y$3!vz2!sEB2!tmB8or_morphC!tN77iff_sym!u5>7inj!yp$!sI=9is_nonneg!t[69SatDivModCZ_mod!sP&!sWJdiv!sW2!wp;7div_mod!u^83not!s`<=mod_pos_bound!{P<:comparison!~B/!sL>2K!~/=1!#6jr9LiaTuning9zify_done!uiAneg!ui%!sM+5!wG$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!v7<4list02I!x_5:ZM!zx,!tv$!v,$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!uFN1!s{K4!sO67EnvRing3Pol!#J$>1Z03!wvB1I!sFA!wj76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vbC7!sQ'!#<M6!su%5eKi!~s>4uni!t\?4kind!x<8!t|34K!t|L1!xb>5PExpr!{vF3Op2!{K8!sp2!#9v<!ur%!sF=6opti!#5]$!utD5!sJF3!sJF6!unI!v`F3!spI3!spE5!ys<8B!u-&!sH6!~x-CZ!sT$Checker_s!#:E?4bool!#:?=!sF%1!t@A=!t@0!sR6!}@&4find!uxE4!t\=prod01!#T~~!#T~-bound!#D~z8SEGTOP_A!#YMw3SHB!#N{<pow!uLz9STACK_WIN!#HUzU!t0%TOP!uV<>pow_pos!#D3B:pow!sJ&K!{G@!#<[/!#3_F7!#N[75False00!#Q-~!#Q--po!z{r:RT_release;flags_range!#TSz9!t2%off!u=~!u=$apart!#J&7:not_eq_sy!#W2{@!#[/+!vn~efs>kFakeStackSiz!t5r!zE2>!uK%shad_in2!t:~oc!v_%!x4&_all!t<~ocE!uP,!tA/!#Px?pos!#3<E!#?NE7!#Hn=N02!#P5r!#_y$5munch!#[[;3app!tGy<!tG$_weaken!t1y7outside!t+y6sub_fpI!#FsB!#Jp+5Lists4List9nth_error!#<:tstate>startup_grants!#HiC1!tt7<!tt+_In!sG72I!x%p1B6RT_sep9geo!u0%!v=z8!t'$_ok!u5rLayout?K_LOW_SHADOW_!#pmr!t3&@K_HIGH!t4'hi!#Z5+Arith8PeanoNat3Nat;lt_ge_cas!#ts4!#g@%e!#f;{5!#<q$!y?|!#=x%!#6^3!#d+-;!#j5%_rev!#eyCe!ssB9not!#dz7!#67,fs!#k1<3snd!#DW~!#DW$6dw_gen".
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
Proof. exact (art_avoid_gen Σ m WS HA rs_img rs_grant (fun lo hi a n H1 H2 H3 H4 H5 H6 H7 H8 => rs_shad lo hi a n H1 H2 H3 H4 H5 H6 H7 H8) rs_prb rs_secmap). Qed.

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
Proof. exact (art_avoid_gen Σ m WK HA rk_img rk_grant (fun lo hi a n H1 H2 H3 H4 H5 H6 H7 H8 => rk_shad lo hi a n H1 H2 H3 H4 H5 H6 H7 H8) rk_prb rk_secmap). Qed.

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
  intros FSB c c' p q HF Hc Hc' Hp Hq Hne. rewrite !shad_frame by lia.
  destruct Hc as [ -> | [ -> | -> ] ]; destruct Hc' as [ -> | [ -> | -> ] ]; cls_norm; lia.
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
Hypothesis WM : wmono bsegs m m'.
Hypothesis P_hint : fs_hint FSB K m' (fss_hint g + j + 1).
Hypothesis P_const : fs_const FSB m'.
Hypothesis P_flags : fs_flags FSB K m' (upd (fss_flags g) (Z.to_nat pos) 1).
Hypothesis P_wr : wr_at bsegs m' f (fsz K).
Hypothesis P_last : rw_cells bsegs m' (f + fsz K - 8) [C8 (Z_to_bv 64 (fl_base FSB K + pos))].
Hypothesis P_sh : wr_at bsegs m' (shad f) (fsz K / 8).
Hypothesis P_free : fs_free_frames FSB K m' (upd (fss_flags g) (Z.to_nat pos) 1).

Lemma push_cls : K = 0 \/ K = 2 \/ K = 1.
Proof using Hk.
  clear - Hk. destruct Hk as [ -> | [ -> | -> ] ]; [left | right; left | right; right]; reflexivity.
Qed.

Lemma push_pos : 0 <= pos < NF K.
Proof using Hk.
  clear - Hk. apply Z.mod_pos_bound. pose proof push_cls as Hc. unfold NF. destruct Hc as [E|[E|E]]; rewrite E; reflexivity.
Qed.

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
  (* the new frame is not busy yet *)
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
  - (* the fake stack *)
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
  - (* budget *)
    destruct W7 as (B1 & B2 & B3 & B4). assert (E : rt_pot (fs_push Σ k g' f) = rt_pot Σ) by reflexivity. assert (Ec : credit (fs_push Σ k g' f) = credit Σ - 1) by reflexivity. assert (Ea : aw (fs_push Σ k g' f) = aw Σ) by reflexivity. unfold budget_wf, pot_ok in *. rewrite E, Ec, Ea. split; [lia|]. split; [exact B2|]. split; [lia|].
    exact (fa_ok_ext Σ _ (fun c Hc => conj (Z.le_refl _) eq_refl) B4).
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
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#%3Ip%1p%2p%3p%4p'2g0000S10Q10g000NS11g000hS12g001DS13f1f0O!s4$ag003>S14p,2ΣO1O1S15O2Q12Q13Q15g004YS16g0057S17Q!s%Cg005\S18!s7'8!sF18!s8%g006AS19!t?%:O1S1;O1!s$KS1<O2S1=f1O2O2Q11!t}%f2f1!uL$6fS1>Q15O1S1?!uC&>Q1=O1S1@f2!s[13f2!s[$8@Q!u|0A!s_$p,3uspf3O!sK%9_g00;MS1B!v@'!vC&;hS1CQ16!ua-!uS&DO1S1EO1S1Fg00<ES1Gp,1kO!u2$S1HQ1FO2S1I!sq%!si1!s%5!so$J!v17KO2S1LO2S1MQ!tm&LQ13g00<e!t#$!tE+S1Ng00>ES1O!sG%>eg00@E!us$!sK$2O1S1Pp,1jO2S1Qg00Ab!sg,1S1RO2S1SO2S1TO2S1UQ!v/,T!u9$9!t7%V!uLI!s%+8Q1D!t0%WO!xi8O1S1XO2S1YO2S1Z!tF'Yg00C=!u]/Q1SO3S1[O2S1\!tm-[g00D`!uC0]O2S1^Q1=O2S1_!sR'?!yJ$[O1S1`O2S1a!sk-`g00F<S1bQ1]!x-&cO2S1dQ1@O2S1e!sO$Ag00FYS1f!y[%!u{48!s+'!y@&gO1S1h!u`/iO2S!wJ%kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2!tl$MQ1qg00G6S1rg00HZ!v,-5Q1S!tW%O4S1sf6f5O3f0!s[%!sd$UQ1pQ1rQ1sf:f9!sC%!s:%BQ1ZQ1o!sC&>f=!sC%!s:%BQ1\Q1n!sC&BfA!sC%!s:%BQ1_Q1m!sC&FfE!sC%!s:%BQ1aQ1l!sC&JfI!sC%!s:%BQ1eQ1k!sC&NfM!sC%eQ1kg00J7Q11g00KbS1tQ10!u_+g00L<S1uO3S1v!~D$!sE0!wK'!w9&wO3S1x!sJ79O1O3S1yO2S1zO2S1{g00LZS1|!#3A+RfQO2S1}Q1H!#3l%IfR!#3d$B!sL'}Q1T!sC&V!sC%S1~!sF1[!sF&^!sF&20!sF1`!sF&d!sF'1!sF1j!#4X-!sI&2g00M5S23O2S24O2S25O2S26O!s?$QS27g00N8S28g00NPg00O0S29!#9&$OPS2:!sP$Oo!#5h&2S2;g00QMS2<!sA$RoS2=Q1GQ2;O1S2>!s1$<!sP%?g00SKS2@Q2:Q10Q28!sD$=g00T0Q2;Q2>g00TRS2A!sE$>O2Q2<!sh'Q!s<%!sv+O<p,4HlenO4S2BQ2?Q27!xH&2:p,!x~$TlS2CO3S2D!s@3UKS2EQ2EQ2C!xb$2FO3S2G!sJ,!sB+3S2HO2S2IO2Q!x]$UjS2JQ2DQ2IQ1vQ1zQ!uH+!sd$O1Q1!so$10O1Q2:Q2:g00VR!yf+f1!sI$f0O1O3!sZ%f1f0O3g00Vo!#<t$O3i201ypB0120i211x!s1$1S2K!tl$!zT+!v4'!#7m'2LQ2CQ1u!s@'uO2O<Q2JQ2GQ2HQ1xQ1y!u$A!t03LQ2FQ1w!sw'w!sw%!shR!vl%!|S'!sr'!#8b&O<O6O6p,2HkO4S2M!w0%WRS2N!}4'2Q1u!u^0OQ2N!y0%!sB'!z$+P!sA$!z@$Q!sD&2>O2S2Rg00X7Q1QQ1RO2S2S!sb'Q!|\&u!s?$!s1'SO2S2TpB1000!s+%S2Ug00Xh!#81'2V!sS']!s^,F!s1,cO2!sf1Wg00YYS2X!si,Yg00Z:S2Z!y9'FQ1uO3O!#4U']Q13Q1C!s?$cO2Q1O!sc,[O2O3!t''\g00ZSS2]!sF%Q2Ag00[:g00[`O2Q2=!tm'eO3S2^!#:[&uQ2[!sE%2[!sE$O2S2_g00\FS2`g00\bS2a!tB,beS2cQ2bQ2X!vj,dQ!u7,R!u7$S2e!u:,Q!u:'RQ1b!s\,fO2!w-$!u:,gQ2]!sF,h!u''!w]$BQ2T!s7$S!s7$!vz'S2ig00^F!s],j!sL$!tU$!s]%!s4%S!w_&S!s?$S2k!sh,lg00^m!sh,mQ2e!u2&2f!uE$!sP'ng00_S!sP,o!sP,1SQ1Q!sP,pQ2`Q2a!sQ,qeS2rQ2qp-0p-0!sX$!s%0g00`9S2sg00`YS2tg00aES2ug00b1S2v!sI%bZS2w!s1%cC!yG%O2S2xg00clS2y!u&$!#54$FO1S2zO1S2{O2S2|O3Q!sl$Q!sL&!s_$}!s4'CO2S2~O3S3!#4<$dUS31O2S32Q2sQ2tQ2u!se'|g00eAS33!tV%ejS34!s1%fKS35!#Cr&36!t&'zO2S37O3O3Q!sz%8!sz&!s/,!t44!t+$Q!t#$Q35Q1E!sz%9Q37!u?,!u4+!#7W%2S3:O3S3;!t8+<!u44w!s+$x!sn%30!sP+=!tYC9Q!vb$!t'->!sY'!t4'!sk+!sb36!sb&7!sb+?!sY3!s/,>!tX3!t7>!s/,<!seF!s\5?!snO!sJ5!sA+!x@=!sJH!uN5!urG!vbcg00fiS3@Q2tO1O3!s$~!s$2g00gIS3A!tG$g00giS3B!y?$!s+3g00hGS3CQ10f6O2S3Df6g00heS3EQ10O1O4f4Q!s2,2Q!sR%5O2S3FO4f1!s7&3O2O4g00iCS3G!sT$g00iaS3Hg00jES3I!s;'k0S3Jg00kOS3KQ3Kg00koS3LQ3HQ!sL&Q3JQ!sB$Q3Lg00lOS3M!sB:m3S3N!u?%m^S3OQ10Q1gO2S3Pg00nAS3Qg00nhS3R!sA$uO2S3S!ty$oKS3TO7S3Ug00okS3VQ3KO1g010MS3W!t?7Q!tV9Q!tQ$Q3PQ3QQ!tR&JO2S3XO4Q3TO7g0111S3Y!sc7f8O6S3ZO7O8Q!tQ&!v%:!s=<!tc@S!tc$P!tX&S3[!t4,!uZ:!tu99O6S3\!t;BX!t;0!uJFg011US3]!uOV!w-%DO2S3^g0129S3_Q3S!tJ&Q!szX^Q3_Q!yA&wO2S3`!su+!s^L!#W4'3a!u~,7S3b!xMD!sHE!uJUg012`S3c!vQ-9O2S3d!s4'!#QS%2O3S3eg013CS3f!sC'8!uB+g!yW+h!v&B!t9%g!v,'<O2S3iO3Q3fQ3d!v0+!ua,!wnWe!st$!t8&g013j!s1$!t@%FO2S3jQ3^O3O3S3k!x1I!ss%kQ3j!tz4O8!s$'g014!sl-LO2S3lg014of0f2Q2Ag015aS3mg016AS3nO2Q1tQ!s6%af0f2O2Q3nO3dg017M!t}$uf1O3O4S3oi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__p!sz%;i2<4__p!sz%<!#E1:Q2=f4!#6Y%p!#G9$f5!#9E$qf7!#G-&!#H<$!#90$rQ1Bf9Q2=f7f6!#H;+!#Y5'f5!#I\$3s!s90w!#R3$!s3%!#Y&&!#e4'!s?$6!s_$!s60!s\,6!s\62Q13f4!te%tf6!#I<%3f6!zx$f4!sO1!uM&uQ13f7!#MN$f8O2O2S3v!sa'Q3v!zB$f5!uP,!s+>125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0Q2TQ2k!#Km$!#_T-fbfcf4f5f?fAfaO=i2=7__arith!yD$=!u;,bfaO2S3w!#\5-bO2O2ei2>3H10!sW$>i2?2H9!s2$?i2@2H8!s2$@i2A2H7!s2$Ai2B2H6!s2$Bi2C2H5!s2$Ci2D2H4!s2$Di2E2H!sz%Ei2F1H!s1$Fi2G6__sat!t1%Gi2H7!s6$!tN&Hi2I5cstr1!s5$Ii2J!s5$!sD%Ji2K4cstr!s4$Ki2L3Hk!sA%Li2M5Hlen!s5%MQ1|Q1~Q26Q!#Zk%MQ1{Q!#UU'!#UD,2PQ2QQ2RQ2SQ2UQ2VQ2WQ2dQ2gQ2hQ2iQ2jQ2lQ2mQ2nQ2oQ2pQ2rQ2qQ2YQ2\Q2^Q2_Q2cQ2b!|9=sQ!#I6/7!#Ig-x!sE32|!#Ja-y!#E0&!s/+x!s/4yQ!#EF/S3z!s/%Q!#D<%!#D10CQ10f4O2S3{f2Q!#CW&!sH/!#D$$f6Q3DO4f3!#D9+O4Q!#Co%!#@<RU!#?gC!#BCE^!#7{'!#Ap_!#ACD\!#>8D!#A$P!#9}G!#<2'^O3S3|Q3aO3S3}!#;<,!#=6$hO2S3~!#;?&XO2O3S40!v:+!tWe!t&+KO2!#;^%|!t,K!#=o\~!#=IN~Q3iO3S41!#=L1S42!#?Kf|!tZI}!#>r;Q3lQ3opB2122!s+$3!s+$!#<{$!#<s$!#<k$7!#=5$!#=,$!#<}$!#<u$!#<mA!#<c,4O2!#<`,!#<V&3q!#<P+!#:@$t!#E}+!#:i%X!#;/$!s5$8!x]$Q3u!#;A'3tf9!sE+9!#C[$43!#;d/!#;[%f8O2S44!#;S'44!t9,!#;X~Q15!#_n$Q1Nfbfcf7f8fSfWfaO=!w6$!#;G&3w!#p0-!#;>$!sG$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#:r$I!s+$J!s+$K!s+$L!s+$MQ1|Q20Q25!#9y~!#9yJ!#:#7!#`i/{O1S45O1S46O2S47!#\U,!sM$45O2S48O!#_X'49!#:0;!sA6y!sA=x!#;%;!#^1447O3Q48!tR+:!s}':!tR4:!t7F!#<C<!sw>!t$6!sn>9!sJ<!v_G!w'~!w''!vbA!#?2&!s$~!s$$!#@:8!#@F37O2S4;f8Q!#]A;!sY48O2!sV05!#@^-!#A198!#A1~!#A1V!#>8$WO2S4<!#TC&4=!#ZU::O6S4>!#AZ~!tH;;O6!uFA4<!#]104?!tuH!#=aVXQ!#[bd!sj%!#[WI!sS%!#[G/4@!uQC!sHE!tCA|Q3fQ41!#D,f40Q3fQ!#[<'!u0D!#BIDh!u3G!#CE/A!#Az+!#A~bi2N4__x!s@%Ni2O4__x!sH%O!#BBG!#BH38O2f9!#BH1;Q2=f9!#Wx88!#W?18!#W?-8!#W?0S4B!sO,9!s_29!s_/9!#Wx2!#Wb$!#5r$CQ43!s:+:Q1X!#DK$!#A>%4Cf;!sD+;!#X<$6!#CV,44!#Cy-f:O2S4Df7!#CHG!#CTTN!s+$O!#C`8S!$8e0RQ1]Q1[!#Cl'?fAfKfOfaO!#C7$!#Cp-!$4Z+!#Cp~!#Cp11Q24!#CpY!#CL2!#D&F!zp?!s%+!#=\$!#Cv746O1S4EO1S4FO2S4G!#Cv3EO2S4HO!#Cv+I!#>T&!s/=!#E18!t?%F!$>s'2!#XW+2}!t/-J!sl347!#Xb+2~!sP-K!tY=!sk'!sJ+!#Ds5GO3Q4H!st+L!sY'!s/P!t74!t@548!#Zr,:!u6-M!t@XL!t@4!sn+!u~5!sJG!s/YM!t14!sJG!u`Y!sn5!uN5!vb~!vbX!tp~!tpc!$#~~!$#~9!s$k!#J?I9O2f;!#J<M:!sV26Q4;!#J70Ff3!#J<1;!sh0;!#J~0!s$%!#JKZ!#J%B!#FO/!#B[&!#H>B_!#av08Q1;O1O2!s6':O2S4NO3!#Bd&!#JS[!#LXC4=!t{Ef!uX,!#L/~!#L/:=O6Q!#KZH!#IQ~!#IQ,!w{,8!$T6,4OO1O2S4P!#Inf!#~S'!s|'Q!#I~O!#e>\4Q!#MoG4P!$#-;!t`:!#SoVS!t`$N!t`IN!#lp1!t`+!#L/2!#g3gN!#K{$i2P4__x!s@%Pi2Q5__x10!s5$Qi2R!s5$!#}\$R!#LO%!#DTF3s!#Jw%:Q13f;f5!$F}+Q2=!#|L$!$F4%f7!#J^%f;!$O1$!#}~07!sN$f>Q2=f<!#{j$!#M%2;!#LH1;!#LH-;!#}x:<!s\2<!s\/<!#L~444f<!tv%!tU$!#LL+=!s<%>!#LB$!$K7'!sT$!u'$=!#L|-D!#MD-f<!#Od$!#LyQ!#M,`P!s+$Q!s+$R!#M?$!#M9$1P!#M90@Q1?Q1Rp,1jQ1cQ1`fbfcf2!#~\'CfGf`p,2HjO!#LN$!#MG-!$Z[+!#MG~!#MG12Q23!#MG~!#MG4!{t<!#AV$!#d[5!s/~!s/~!s/G!#D8_!#BjC4;!#e=-f7!#Bc6!#B'%7Q3D!#BO0{!#eNh!#7fE!#B%4W!sr\!$C=&Q3\!$Bu~Q!#:A-!#BLA>!#c6D!su-!#e^z4Q!#e^d!sj&!#e^H!sS&!#e^0R!#C3CR!#AzfEO2S4SQ3fg017l!s?$!$@c'i!$'0$T!#B5~!#B5$S!vFH3g!#B5/S4UO!$B@f!uW,4U!$%I-!#A>k!#f5E2=f3!#@E-4f7O2f8!#@=14!#@=$:Q2=f8!$$6-!#?O+7!#?_17!#?_-7!#?_14BQ12f8Q1ff6!x]%!$%^+!#e-%f7!t6%!#ef'Q1ff8!sS+2f8!#gp-!#?7o!#e8?AQ1R!$qS%!$>R-Bf_O!#>@$!#>m-!$r&/!#>p~!#>p,2`!#Sa&O4Q1rQ2sQ29!x\%O2S4Vg018OS4W!xr'HQ1IO4Q2sQ4VQ!s=,TQ1V!s=6[Q1^!s=6`Q1d!s=6j!$zA&Q3@Q4V!#<4-fRfQO3e!$x_%!s3%i2S2Hc!u>$Si2T2P!{?%Ti2U2P!{Q%U!$pu$n21010!s#$12!s/&!sF$Fi2V2P!|'%V!sR'01!sR;W2P!|]%W!s~+!sR<X2P!}7%X!sREY2P!$J;$Y!sREZ2P!$Iy$Z!sRE[2P!#K}$[!sR?!$D/$\2H!tR%\i2]2H!t2%]i2^2H!sj%^i2_1n!s1$_i2`1a!s1$`o").
Qed.

Lemma dw_hint : forall c, (c = 0 \/ c = 2 \/ c = 1) -> c <> K -> disjoint_from (sm_W K FSB pos usp) (FSB + 8 * c) 8.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#&,8p%1p%2p%3p%4p%5p'2g0000S10g000NS11g00KbS12Q10f0g00L<S13O3Q11Q!s;,4YS14g0057S15g006AS16O1O1S17O3!sO'Q14Q!s=$3O2O2g00Z:S18!sD&1g00<ES19p,1k!sJ$1g009_g00;MS1:g000hS1;g001DS1<Q1<g001ag003>S1=p,2Σ!tA%>g00;hS1?!t?$5!s%'!t_&@O1S1AO1S1BQ!t<+2O2S1CQ1BO2S1DQ1<Q1>!sd1!s%5AO1!s$5S1EO2S1FO2S1GQ1:Q1;Q1F!t{%<e!s|$!tB+S1Hg00>ES1I!sG%>eg00@E!uA$!sK$2O1S1Jp,1jO2S1Kg00Ab!sg,1S1LO2S1MO2S1NO2S1O!t@'<Q1N!w5+2S1P!uII!s%&g005\S1QQ!vK%RO1S1S!ud7!tS%TO2S1UO2S1V!tN'Ug00C=!ue/Q1MO3S1WO2S1X!tu-Wg00D`!uK0YO2S1Z!u$PQ1Q!s/4!s5+!s8%!xm&[!u+'\!uG;!s$1S1]O2S1^O2S1_!u-%g006fS1`Q1>O1S1aQ1`Q1WO1S1bO2S1c!uT-bg00F<S1dQ1Y!yt&eO2S1f!sZ$^O1S1gO2S1h!s}%8@Q!{00ig00FYS1jp,3usp!v'4Q!s+'!uS&kO1S1lO1S1m!u6,nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2S1vO2!u0$GQ1vg00G6S1wg00HZ!x2->Q1M!tZ%O4S1x!wj'?Q1Bf4O2O2Q1BO3f0!sl%!su$OQ1uQ1wQ!sT28O2S1y!sW-!sN%:Q1VQ1t!sW6<!t,0!sK%:Q1XQ1s!sT6@!sT0!sK%:Q1_Q1r!sT6D!sT0!sK%:Q1cQ1q!sT6H!sT0!sK%:Q1hQ1p!sT6L!sT0hQ1pg00J7!#6?'!v|-3O3S1z!s@77O3S1{!s=4!#6N&S1|O2S1}O2S1~g018oQ1:g00RoS20Q13Q1>O2S21!tv$!sj%I!tp$EO2S22!tH%23!{E'1:]!sX&4!{2'^Q1iO2S25!sJ+<=S26Q1aO2S27!sM'gQ1<g01=VQ17!tm$\O1S28O2S29Q26O2S2:O2S2;!sW$1!t%'aO2!se'>O2O2S2<!sx&2:!tG&=!|a'ig01>3O2g01?TO2S2!tw$?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2E!{A%21Q2E!wi6R!wi/!sK&:Q23Q2D!sT6V!sT0!sK%:Q24Q2C!sT6Z!sT0!sK%:Q25Q2B!sT6^!sT0!sK%:Q27Q2A!sT6b!sT0!sK%:Q2;Q2@!sT6f!sT0!sK%:Q2<Q2?!sT6j!sT0!sK%:Q2=Q2>!sT6n!sT0=Q2>g00LZS2F!xT'<!sV0q!xT%G!#5j$2HQ1C!xq&DQ2G!ss%!y7'2HQ1N!sD&P!sD&S2I!sG1W!sG&Z!sG+J!sG1b!sG&f!sG+K!sG1o!sG$!#6g%!sJ'Lg00M5S2MO2S2NO2S2OO2S2PO2g00MQS2Qg00N8S2Rg00NPg00O0S2SQ10g00OPS2T!sP$Oo!#7{&2S2Ug00QMS2VO2Q20Q19Q2UO1S2W!s1$V!sK%Xg00SKS2YQ2TQ10Q2R!sD$0g00T0Q2UQ2Wg00TRS2Z!sE$WO2Q2V!sh'Q!s<%!sv+O<p,4HlenO4S2[Q2XQ2Q!#3m%2Tp,1kg00TlS2\O3S2]!s@3UKS2^Q2^Q2\O1O1S2_O3S2`!sJ,!sB+3S2!~n$!w3$~g00UjS2cQ2]Q2bQ1zQ1}Q!uH+!sd$O1Q19!#4A$O1Q2TQ2Tg00VR!#5@'f1!sI$f0O1!#Dw$2Tf1f0O3g00Vo!s1$2O3i201ypB0120i211x!s1$1S2d!tl$!#6-'!v4'!#B_'2eQ2\Q13!s@'3O2O<Q2cQ2`Q2aQ1{Q1|!u$A!t03eQ2_Q17!sw'7!sw%!shR!vl%!#8,&!sr'!#CT&O<O6O6p,2HkO4S2f!w0%WRS2g!#8f&;Q13!u^0hQ2g!y0%!sB'!z$+i!sA$!z@$j!sD&2WO2S2kg00X7S2l!#8x+m!se'>!|\&3!s?$!s]'!|A$npB1000!s+%S2og01A6!v1$8O2S2pQ!#:0%7!s^,8!{p&3Q29O2!sf1q!t6'7O2S2rQ2Mg01A^!sw%f1O3pB0000i222Ha!xf$2S2sQ!sP$!t-'!s{/!sF$tQ2lQ1KQ1LO2S2u!t1'K!uL,L!s1,!~Z$v!td1wg00Xh!#C['2x!sS'Y!s^,B!s1,e!uL3yg00YYS2z!si,{Q!#Lz&Q1BQ13O3O!#>F'YQ1<!#68$!sr$Q1I!s^,|O2O3!s~'}g00ZSS2~!sF%Q2Zg00[:g00[`O2S30!wD'BO2eO3S31!#=P&3Q2|!wM%2|!sE$O2S32g00\FS33g00\bS34!tE+35eS36Q35Q2z!vh+37!u:-L!#?<$38!u=,K!u='LQ1d!s\,9O2!w+$!u=+3:Q2~!sF,;!u''!w[$:Q2v!s7$M!s7$!vx'S3<g00^F!s],=!sL$!tU$!s]%!s4%M!w]&M!s?$S3>!sh,?g00^m!sh,@Q3!uE'39!uE$!sP'Ag00_S!sP,B!sP,1MQ1K!sP,CQ33Q34!sQ,DeS3EQ3D!vW$!|g&3F!vW-E!xk2>!vT'E!vT$!sY%O2!|}$!t6,G!vQ$>Q1EQ!xT,E!xT&H!uv$n!xL$2!sf&S3I!ti'!tT'JeS3KQ3Jp-0p-0!tK$!s%,g00`9S3Lg00`YS3Mg01BBS3Ng00clS3OQ10Q2\O2S3Pg00aES3Qg00b1S3R!v_$PQ!s/&!sP%^!s%'_O1S3SO1S3TO1S3UO2S3Vg00eAS3W!tF%ejS3X!s1%fKS3Y!#R5&3Z!st&3SO2S3[O3O3O3g00dUS3\!u[%]Q3LQ3MQ!s/,Q!tW'W!s+$!sj+TO2S3^O3S3_!sH'[!t|'_O2S3`O3S3aO3Q3!u]$b!sw4^!s^-!t'+`O!{m$c!s^+d!s^'!s/5Q!vB33UO1S3eO2S3fQ3_!sj+g!sX'!s/>!ss+fQ!tL-h!sE'h!siF!t+G!u_+fO3S3iQ3^!t:+j!sS'j!s\4iQ!vh-k!sN4d!tt4!x,+b!s/4N!yj-\!y/%l!t9-P!tx4VO3Q!yD%Q!y='m!tH4d!v+O!s/5b!s/=m!s/4!t:+!vP5NQ!uCB!yA+eO1S3nO2S3o!uV5p!sv'k!s/4!w;5!s/+!s\>!|f5!sJ5p!t$=j!s\F!v'5!se+!va5!w6>!x/Yd!tC=!t15!u{+h!s\4!u`5!uN5!tpY!~%Y!#4,=!uE5!s/>b!swF!u<}!s/5!vt5!#3]a!~q~!~qa!~&ug00fiS3qQ3MO1!#<4$!s$~!s$~!s$~!s$Pg00gIS3r!vo$g00giS3s!#@P$hGS3tQ10f2O2f1Q!s=$Q!sC+eS3uQ10O1f4Q!sM%5O2S3vO4f3Q!sA&O4O4g00iCS3w!s7$g00iaS3xg00jES3y!s;'k0S3zg00kOS3{Q3{g00koS3|Q3xQ!sL&Q3zQ!sB$Q3|g00lOS3}!sB:m3S3~!tu%m^S4!#DE$[O2S41g00nAS42g00nhS43!sA$3O2S4!ty%oKS45O7S46g00okS47Q3{O1g010MS48!t?7Q!tV9Q!tQ$Q41Q42Q!tR&lO2S49O4Q!t2%:g0111S4;!sf7f7O6S4<O7O8Q!tT&!v+:!s=<!tf@4!tf$1!t[+=!t4+!u]:!tu:8O6S4>!t;B9!t;2?!uMFg011US4@!uRV!w4%!#n+%2S4Ag0129S4BQ44!tR&Q!t#XAQ4BQ!yL&7O2S4C!su'!s^M!#uB'4D!sc&O7O7S4E!xUD!x>F!up%6O2S4F!w4+G!t$C!tJDg01BnS4H!wR\5!uk+I!v%$A!uq'6!tjD!wnW!t3%!xZa!sj%!xOJ!sS%!x?1J!|`,!tNUg012`S4K!t+$!s+%Fg013jS4L!s4$!yc%BO2S4MQ4IO3O3S4NQ4MO3S4Og013CS4P!sb+Q!s]&MQ4A!sR%Q!uPI!sf%Q!t#$Q4PQ4N!u[,8!s$/g014M!sp,|O2S4Rg014of0f2Q2Zg015aS4Sg016AS4TO2Q12Q!s6%af0f2O2Q4TO3dg017M!uU$3f1O3O4S4Ui234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:i2;4__p!sl%;i2<4__p!sl%<!#Vy7Q20f3!#9G%V!#Zi$f4f5O2f6!#Z['4W!#XC$f4O2S4XQ1:f8Q20f6f5!#[k,4Y!$-7+4Q!$-G04Q!$-',4!$-'0!t&&!tP$Z!sY,6!si26!si/6!si1S4[!s?'f7O3g01CRS4\!tg%!si,7!sy27!sy/7!td2!#pj,f7Q1yO2S4]!#bX%!s8$?Q1Bf9!tM%^!#^7%<Q4^!sJ%4]!v9,!s+J126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0Q2vQ3>!#`4$!#hY'p+01IQ1>f7f8fEfdfhp+01Gp+01HO>i2=7__arith!z,$=!#sB7!sS%!uH$_!}`&`!#sE-4_O2O2ei2>3H10!so$>i2?2H9!s2$?i2@2H8!s2$@i2A2H7!s2$Ai2B2H6!s2$Bi2C2H5!s2$Ci2D2H4!s2$Di2E2H3!s2$Ei2F2H2!s2$Fi2G2H1!s2$Gi2H2H!tF%Hi2I1H!s1$Ii2J7__sat!tb&Ji2K!s7&!s_%Ki2L!s7&!s|%Li2M!s7&!tA%Mi2N!s7&!t^%Ni2O5cstr!sh%Oi2P!s5$!t0%Pi2Q4cstr!s4$Qi2R3Hk!sA%Ri2S5Hlen!s5%SQ2FQ2IQ2PQ!#r|%fQ1~Q!#mf'!#mU,2iQ2jQ2kQ2mQ2oQ2pQ2qQ2sQ2tQ2uQ2wQ2xQ2yQ37Q3:Q3;Q3<Q3=Q3?Q3@Q3AQ3BQ3CQ!#d-%{Q2}Q31Q32Q!#gq$3FQ3GQ3HQ3IQ!#bg,!~o6!#L#%!#Xe'`!s/%g00bZS4a!s1%cCQ!#7s'bQ3lO3Q3P!#7L$c!#\h$4!#M4&!s/f!#MS:S4eQ!#J#%!#Ic-!#IT%4O2S4ff2Q3vO4f1!s<&3O2O4Q!#IT%!#Evo!v_%kO2S4gQ42!#=d+S4h!#F%B!t$Ag!#A`,@O2S4i!#>f'!#H=~42Q4g!u:+j!#H=C!#GzBi!sx0!u/G!#D7D!#>IFF!#?b&EO2!#>Q%!s?%AQ4iO3S4k!vm+!t]B!#AW_Q4O!tJ$!t<,!#Kf89O6S4l!#@;-Q4RQ4UpB212!#4]$!#4R$!#>2$6!#>b$!#>Z$!#>R$!#>J$!#>B$!#>:$i2T4__p!#?$$T!~Z<2!#=Q%!#r3%f5f4!#>H-!#=A%5O2S4m!#>E'5f6!#;2+!sI&2O2S4n!#9X$f!#zh&<!sQ'!#<q+5!#tx$4o!s90!#=++5!#>#2p!#=//5!#<u%!s|&BO2S4qQ1<f7f8O2O2f<!#<rE!#<fI!s+$Tf0!tL$P!#;}2I!tm%rO2!#=4&LQ1MQ1H!#=-':f;fdf~!#<R$=!x/$!#<t&4`!$0U-!#<T%!sH$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#;d%!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#:[$JQ2O!#:[~!#:[n!#8_:!#[?%2Q4f!#8Z$!s=03!s625Q3vO4O4!#8w[!#8?nQ!s%'6!$Df%2S4s!#7<'t!#8Q`!#7|es!#8v1u!#8#~!#8#9T!#8#'A!#7q~!#7q3!t<'S4vQ!#7Yr!#7QA4WQ4YQ!#6b-TO2f5O2Q!#5z'4qf7!#5Z}ZQ!#5E-!#KS$W!#5E1v!#5E:!$>S+!#5E~!#5EVKQ2N!#5Ej!#4y5!#5WE!#5E6!xm3!s%5!#I-2!$+:03nO1S4wO1O1S4xO2S4y!sO'o!#{>0X!s+$Y!$Y;$2!$#Z%P!#H?$!#IQ%z!#Hj&z!tD4!#|&04wO2S4{O3S4|!sH'V!sy$S4}!su+~!sl34{!sS-_!tG,50!tG3!s/>!v$54xO1O2S51Q4|!sy+2!sU&!s/+!t&G!s\G!uD,!w0+f!s8'a!s+$b!v{&l!v{/53!t%'!s/~!s/`!xmG51O3S54Q4{!uN+5!sn'5!sn<!s/6~!sSO!we4!tg+54Q!z/,56!s`=3!s/~!s/~!s/~!s/T!x4l!yH+6!s\~!s\&6!se3!s\}!s/,!v5=!xB~!xBX!s/~!s/|!wv?!#8;N!wvG!t:6!#5FE!vP~!vPX!s/5!u&6!#;w{!s\6!#>-'!#3GO~!se4!tp}!s\F!xB~!xBX!s/5!u&6!#=D~!#=D:!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-~!#=-A!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&J!$Q-~!$Q-~!$Q-~!$Q-X!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$?!#|{7!$6R$!$6m39O2f;!s2&;O2O4f6!$YL-f!#}h85!sX&7!sX$3!s~6:!s~%!sp'!t2+8O2!#}z_!#}XC!$NN/!#z+&!#|9BB!#zz&!#r5$mO2Q41O3!$5J&!#}~[!$#wC4t!tkEP!uH,!$#Z~!$5/:=O6Q!$#EI!#}iV9!$SIe9!$SIN9!$SI457!uQx!$%e1]O2O3S58!x@$!z#%SO2S59!u-I!sX%QQ1R!#vN$:!sn$!$Yt&!$&ZE!$+'C!u}E!tpAkQ4PQ5:!$+:I!sr@59!$,-P!$[xV!$YB$!wD'!$[hEJ!sHD!$3<V4!u`$1!xsI1!$Bk1!$/uB4v!wzG!$Yb;!$0$bi2U4__x!sF%Ui2V4__x!sN%Vi2W4__x!sV%Wi2X4__x!s^%Xi2Y5__x10!s5$Yi2Z!s5$!$Xo$Z!$0~%!$&}F4o!$?y%8Q1<f;f5!%2@+Q2!$WU%!$Am&7f9O2Q1;f9!%@F$!$AR07!sN$f>Q20f:!$@6$!sF&!$A:'9!$WP19!$AJ-9!$WP9f4!~x$f<!tJ%=!%UL%4m!sn,<!s~2<!s~/<!s~3!s{$9f:O2f@!sz%@f:O2!sU&:f?O3Q!$Y\4;!t22;!t2/;!t23!%;$%f?O2Q20f?!%Ut&!$Ck,!%<M%f=O2O2S5;Q1BO2f!%@u&<f>!sc$5;O!$YgR!$5i`U!s+$V!s+$W!s+$X!s+$Y!s+$Z!$65$!$ZK$1JQ1gQ1aQ1M!%Ux,Lp,1jQ1eQ1b!$64'5!$Z]%Lfdfhfjfn!$Zc+p,2HjO!$5<$!$6H-!%MT+!$6H~!$6HVLQ2M!$6H~!$6HX!$<=81!$6?4^Q4!%7B'5<!#Su&!s/e!#TA:!$F88!s+%v!#Gs-f2!s2-!#G}8!${$&6!#G}&!#HW+!$FQZ6!#C|C:Q4>!#E-^!$wwDlQ!$w/G!#>PA!#An-AO2S5=!#>[J!$F4`5=Q4Pg017lQ1!$V|$!#CU$n!#CU$>!tTK!$F9f!t<-!#H{8:O6!#=Z0!$FP]U!#<V%B!$FVE10Q!$nG,6O2f7!#;f'!$n:$9!#<Q$!$n:,!#8W%2!#;F$6O2Q4ZQ1;f8Q1jf6!w#%2Q4[!#9M/6!#9M%7O!$V:&Q1jf8!sT&f>!#9CK!#8wH!$Gh4!%]f%!$Gk1iQ1L!s@%!$l@/Xfdfi!$Gs$!#7{$!#8Q-!%^^/!#8T~!#8TR33!#TQ$O4O4Q1wQ3LQ2S!xT%O2S5?g018OS5@!xj'CQ1DO4Q3LQ5?Q!s=,NQ1P!s=6WQ1Z!s=6bQ1f!s=6o!%p'&Q3qQ5?!#7$-Q!%ct$3e!%dm%!s5'i2[2B!{/%[i2\2B!{A%\!%]r$n20010!s#$12!s/&!sF$Ii2]2B!{s%]!sR'1!sR<^2B!|M%^!sR+1!sR;_2B!}#%_!tR+!sR<`2B!$xr$`!sREa2B!$aR$a!sREb2B!$yH$b!sREc2B!#H9$c!sR?!$q{$d2Hc!s2$di2e2P!w2%ei2f2P!vj%f!vjEg2P!vj%g!tjEh2P!vj%h!w>Ei2P!vj%i!sREj2P!vj%j!sREk2P!vj%k!sREl2P!vj%l!sR?!vj%m3Hne!sS$mi2n3Hc'!s3$ni2o1c!s1$oo").
Qed.

Lemma dw_flags : forall c, (c = 0 \/ c = 2 \/ c = 1) -> c <> K -> disjoint_from (sm_W K FSB pos usp) (fl_base FSB c) (NF c).
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#'Ncp%1p%2p%3p%4p%5p'2g0000S10g000NS11g00KbS12Q10f0g00L<S13O3Q11Q!s;,4YS14g0057S15g006AS16O1O1S17O3!sO'Q14Q!s=$3O2O2g00Z:S18!sD&1g00<ES19p,1k!sJ$1g009_g00;MS1:g000hS1;g001DS1<Q1<g001ag003>S1=p,2Σ!tA%>g00;hS1?!t?$5!s%'!t_&@O1S1AO1S1BQ!t<+2O2S1CQ1BO2S1DQ1<Q1>!sd1!s%5!sj$EO1!s$3S1FO2S1GO2S1HQ1:Q1;Q1G!t~%<eS1I!t&$!tH+g00>ES1J!sG%>eg00@E!uD$!sH$2O1S1Kp,1jO2S1Lg00AbS1M!sg,1S1NO2S1OO2S1PO2S1Q!tC'<Q1P!w;+2S1R!uOI!s%&g005\S1SQ!vQ%T!u`5!uh,UO2S1VO2S1W!tK'Vg00C=!ub/Q1OO3S1XO2S1Y!tr-Xg00D`!uH0ZO2S1[!t}PQ1S!s/4!s5+!s8%!xp&\!u+']!uI=!s$/S1^O2S1_O2S1`!u-%g006fS1aQ1>O1S1bQ1aQ1XO1S1cO2S1d!uT-cg00F<S1eQ1Z!yw&fO2S1g!sZ$_O1S1hO2S1i!s}%8@Q!{30jg00FYS1kp,3usp!v'4S!s+'!uS&l!u01mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2!u&$HQ1ug00G6S1vg00HZ!x+->Q1O!tT%O4S1wQ!{0$f4O2Q1Mf4O1O3f0!sh%!sq$QQ1tQ1vQ!sP+8!sP%8!sP'!sG%:Q1WQ1s!sP0<!sP%<!sP'!sG%:Q1YQ1r!sP0@!sP%@!sP'!sG%:Q1`Q1q!sP0D!sP%D!sP'!sG%:Q1dQ1p!sP0H!sP%H!sP'!sG%:Q1iQ1o!sP0L!sP%L!sP'iQ1og00J7!#5u'!v]-3O3S1x!s@77O3S1y!s=4!#6+&S1zO2S1{O2S1|g01Co!yu'3Q!~U%}g00RoS1~Q1OQ1NO2O2S20g018!sQ%~!sQ$>O2S21!s7$!t8%J!xB$FO2S22!tn%23!{F'1:]!sX&4!t<'_Q1jO2S25!sJ+<=S26Q1bO2S27!sM'hQ1<g01=VQ17!u;$]O1S28O2S29Q26O2S2:O2S2;!sW$1!t%'bO2!se'>!u7%<!sx&2:!tG&=!|b'jg01>3O2g01?TO2S2!tw$?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2E!{H%21Q2E!x30S!x3%S!x3&!sG&:Q23Q2D!sP0W!sP%W!sP'!sG%:Q24Q2C!sP0[!sP%[!sP'!sG%:Q25Q2B!sP0_!sP%_!sP'!sG%:Q27Q2A!sP0c!sP%c!sP'!sG%:Q2;Q2@!sP0g!sP%g!sP'!sG%:Q2<Q2?!sP0k!sP%k!sP'!sG%:Q2=Q2>!sP0o!sP%o!sP'=Q2>g01EZfrfq!vy%1;Q1F!wf$Fg01G?S2FfrO1O2S2G!xK&<Q2GQ1M!s=%Q1UO2!sa4Q2Ffs!s\%H!s\,HQ1M!s=%!s\$!ti0t!ti%t!}<'!sr1u!#=u$!yQ'!s='v!sr%M!s/'U!yd$Ha!}6+fwfWfvg01JFQ10fw!s?,uO4O5!zx'<Q2F!#:Y-2I!}7$Q2Ffw!t$%!sK&fwO1Q1M!s<&2I!#A:%LZS2J!ss,1<Q1GQ2Ffx!uy%KQ1M!s2'LQ1C!sw&DQ2K!vZ+!sb$2L!se-IO2!~x%2M!tP,M!#>I,2N!sg&S2O!sj1X!sW&[!sG+P!sG1c!sG&g!sG+Q!sG1n!sG$!#:M%!sJ'Rg00M5S2SO2S2!}i$UO2S2V!uz$MQS2Wg00N8S2Xg00NPg00O0S2YQ10g00OPS2Z!sP$Oo!#;a&2S2[g00QMS2\O2Q1~Q19Q2[O1S2]!s1$\!sK%^g00SKS2_Q2ZQ10Q2XQ19Q1~g00T0Q2[Q2]g00TRS2`!sE$]O2Q2\!sh'Q!s<%!sv+O<p,4HlenO4S2aQ2^Q2W!#7x%2Zp,1kg00TlS2bO3S2c!s@3UKS2dQ2dQ2b!yB%eO3S2f!sJ,!sB+3S2gO2S2hO2Q1|g00UjS2iQ2cQ2hQ1xQ1{Q!uH+!sd$O1!uM$2Q10O1Q2ZQ2Zg00VR!#9K'f1!sI$f0O1!#H`$2Zf1f0O3g00Vo!s1$2O3i201ypB0120i211x!s1$1S2j!tl$!#:9'!v4'!{\&2S2kQ2bQ13!s@'3O2O<Q2iQ2fQ2gQ1yQ1z!u$A!t03kQ2eQ17!sw'7!sw%!shR!vl%!{^'!sr'!{l'O<O6O6p,2HkO4S2l!w0%WRS2m!#<q&!#<R$!u^-nQ2m!y0%!sB'!z$+o!sA$!z@$p!sD&2]O2S2qg00X7S2r!#<]+s!se'>!|\&3!s?$!s]'!|A$tpB1000!s+%S2ug01A6!v1$8O2S2v!#=m&7!s^,8!{p&3Q29O2!sf1w!t6'7O2S2xQ2Sg01A^!sw%f1O3pB0000i222Ha!xf$2S2yQ!sP$!t-'!s{/!sF$zQ2rQ1LQ1NO2S2{!t1'L!uL,NO2Q1}!tY1|g00Xh!#G6'2}!sS'Z!s^,B!s1,f!uA3~p-0!x8$0!~~%`9S3!s-$YS31g00aES32g00b1S33!sI%bZ!s-%cC!s\$BO2g00clS34!~T$dQ2eO1S35O2S36O3Q!s^$Q!sD&eO2S37!s4'bO2S38O3S39!|L$dUS3:O2S3;Q30Q31Q!s/-g00fiS3<Q31O1O3O3!sX$gIS3=!s9$g00giS3>!t;$>!tq%hGS3?Q10f3O2S3@f2g00heS3A!{N$O4f1Q!s2+g00iCS3B!s5$g00iaS3Cg00jES3D!s;'k0S3Eg00kOS3FQ3Fg00koS3Gg011US3HQ!sQ&Q3EQ!sG$Q3Gg00lOS3I!sB:m3S3J!t}%m^S3K!vs$@O2S3Lg0129S3Mg00nhS3N!~n'S3O!t~$oKS3PO7Q!tF9Q!tA9Q!t<$Q3LQ3MQ!sz&7O2S3QO4Q!su%!s^L!#;K'3R!sc&O7O7g00okS3SQ3FO1Q3C!tkV!t,%FO2S3Tg013CS3Ug012`S3V!sG$TQ!vH&5!tQ+WO3S3X!tV&S3YQ!tP`Og00nAS3Z!t7'6O2S3[!t,+\!t,,!xd:111S3]!sB7f5O6!tMBV!s+-[g013jS3^!v9-BO2S3_Q3LO3O3Q3_O3Q3U!s]2Q3TO3S3`Q!v9%a!wi,8O8O8g014M!tR,GO2S3bg014of0f2Q2`g015aS3cg016AS3dO2Q12Q!s6%af0f2O2Q3dO3dg017M!te$3f1O3O4S3ei234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__p!sP%9!#4m-!#_/+!#NA$!s60!#^{+2!#^{0Q1!#Fc+f2!s8%~Q13f2O2S3fQ11f6!sJ$<Q1<f3Q1?Q1Bf5!sO%BO2!s?,FO2f4O2S3gO2!#6f0!#88,6!s+$7!s+$8!s+$9!#H7%!#F0+p+01D!{;%hQ1M!s5+!#F3%!#=,'!sO'Q1>f9f=f^O7i2:7__arith!vw$:i2;7__sat10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@5cstr!sh%@i2A!s5$!t0%Ai2B4cstr!s4$Bi2C3Hk!sA%Ci2D5Hlen!s5%DQ2JQ2OQ2VQ!#D0%lQ1|Q!#>r'!#>a,2oQ2pQ2qQ2sQ2uQ2vQ2wQ2yQ2zQ2{Q2|Q2}Q2~g00YYS3i!#<6'3jQ!#dE&Q1N!#TG$3kO!#V6'!#I`$?!sB$e!s\,lO!#Ik$O3!#;n%3mg00ZSS3n!sK,o!#>t&NO2Q2!#<@&3pg00^F!sM,q!sM$!tJ$!#K&$!s4%O!z8&O!#7x%r!yH'S3sg00^m!sh,tQ3k!u#&3l!u:$!sP'ug00_S!sP,v!sP,1OQ1L!sP,wg00\FS3xg00\bS3y!s[,zeS3{Q3zQ3i!#?-'3|!vV-B!tB$!vS,Z!vS'BQ1fO2Q1J!s^,}!vS/~Q3n!sA%Q2`g00[:g00[`O2S40!v['BO2eO3S41!#Qr&3Q3}!}:%3}!sE$O2S42Q3xQ3y!t6+43eS44Q43!u'$!#D9%45!u'-F!u'2>!u''F!xX$!sY%O2Q22!u$-46!u$$>Q1FQ!tq,F!tq&7Q1:Q2tQ1~Q22!sf&S48!ti'!tT'9eS4:Q4!#4I1!s%:!#@l%2Q!#B<&eAS4;!s1&j!s-%fK!#;&&4<Q!#BD+!s%$35O1S4=O1S4>O1S4?O2S4@O3S4A!#BW/4>O2S4B!s4'=O2S4CO3S4DO3Q3:O2S4E!t[&!s/5!tm'!tK04?O1S4FO1S4GO!sG8GO1S4HO1S4IO2S4J!sD-b!uE%K!#:\$!tM$L!tD'L!tD34@!s/'BQ!v:$Q4<Q4CO3O3S4M!sg+N!s^4!sR'!tF+4IO1S4OO2S4PO3S4QQ4@!sf+R!tO'!s/~!s/~!s/<!v64!xr&!zk$S!vJ'JQ38!wT-T!sd'!s/+!y55T!s/~!s/<N!s\XL!s/ON!s\X!s/bT!s/~!s/3!vb~!vb~!vbE!#4p<!tp?R!s/~!s/~!s/D!xT>!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&H!#=[+PQ4A!#:5'U!sN'U!sN4QQ!#@Z,V!sm7!#>i+W!sm'!s/PV!tK3!s/,N!s/=!#A{?2dQ4OO1S4XO1O1S4Y!#B$+6Q37!#=#,Z!sv'Z!uQ4J!s/'S!#=Z0[!sY'[!tZ3!t~?!uS5!un+!vUt!t15!sS5!sw5!u&5!v;+!#5/4Z!sS4!#6p~!#6p%[!t^=[!sS4!s/+!u`5!v>GE!t:F!tC5R!s/~!s/~!s/D!y%5!y2>!s/+!{Z~!{Z4!#31E!~K>!#3C2Y!$3f%!#IR1XO2S4\!#3#236Q39!#jY$!#3'']!t9']!tT4!#3'~!#3'~!#3'~!#3'm]!t^=]!sS4!#3'|]!tC=R!s/~!s/~!s/D!#3'X!s/>!sn5!vb~!vb~!vbW!#3G=!s/5!~&k!|JP!u{~!u{'!#3bO!~&b!#:K~!#:KV!xo5!|e>!sw>!uN~!uN4!~&~!~&~!~&~!~&%!#JP=!~&}!#GSO!u{~!u{'!~&~!~&~!~&i!xo5!~&~!~&j!#W<~!#W<1!uW,!s\P!#Zo~!#Zo%!s/bL!s/~!s/3!vb~!vb~!vbE!s/+!#3>4!tp>R!s/~!s/~!s/D!xT>!#9J=L!s/~!s/3!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&P!~EP!vb~!vb~!vbW!yzY!s/~!s/'!|wY!#35~!#35%!s/bT!s/~!s/3!vb~!vb~!vbE!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&C!s/4!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&~!~&l!%2J-!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$mQ!%T_%Q!%TZ,!s+'!%T;$f4!s62;Q!%Tu$:O2S4^O4O4f2!sI26!sI&8O2S4_!sI$1!t&85!t&:;O2S4`!s_$3!sI27!sI&9O2S4aO4O4O4Q!%V$%!%Pl;!%Q'V!%Px$S!%y{,4bO2S4cQ3MQ3O!%Q3&4d!%Q3+!svF\O2S4e!si$V!s=-5Q15Q4bO1S4f!$n@$!s>%lO2S4gO3S4h!%P@&8!%SRC!s=9!twRSQ!tX%S4i!ug0!tN\!tC@4cQ3Z!vt/j!t4'g010MS4k!sz[4e!%YA'!%UV8=O6!uL{3O!tP$c!uL+l!t4+!uGW3OQ3U!uG,S4m!uwBe!tM0O7S4n!u_[g01BnS4o!yq:O6S4p!yvI4h!{d-^!wo&4iO3Q4eO3!y|~!v_+!|Y'S4q!%]-a!su$!xM,r!xM,mO8!u:F!%abV!}U+bO1S4sO2S4t!}X0!s}X!sj&!%bVH!sS&!%bF-S4u!udx!y=%LQ4c!%_<%W!tpH!s^&W!#7m,!%Nt%vO3S4w!sq$L!u6+!u1D\!sHC4n!sHD!v?D!|l:!x}F4fO2S4xQ3MQ4t!uL'6!wWw!t3%!z&bx!z&Ox!z&4!vfD!#6Z\g!tbIg!#6W1!t`,!{J]aQ!zZ%y!%gc3`Q3L!#5u%S4z!{fN4zQ3R!|F&!%h@2!s$9Q3bQ3e!%gN$!%gB$!%g9$!%g1$!%g%$!%fy&E4__x4!s4$Ei2F4__x!sN%Fi2G4__x!sV%Gi2H4__x!s^%Hi2I4__x8!s4$Ii2J4__x9!s4$Ji2K5__x10!s5$Ki2L!s5$!%h,$L!%h36!s%;2Q10f6!%bB$4{!s6&5Q1<f:f6!%\S+!s?&7!sO&|!s6&<!%`g,Q1~f8!%aN$4}!%aj$f9f7O2f>!%a\&!%hr%9O2S4~!%^y'!&=n$~f8f:!%hQ+!t/&:!t/$g01CRS5!%c4&5!%^^'<f>f:O2S5!%iG$?f;f?O2f9!u//;Q13Q5!%jR&3f<O2S53!s3&;!%ii0!%kC+>!u`%54!s90!%kV+>!%kV2!&17%f:f=O2!uI%!s6$8f9O2!uP%!uu&8O!&4a'3f=!ur%=f?!sm+!t-$B!%l{1B!tK/B!tK3!s<%fCO3Q5!uA4C!sq2C!sq/C!sq3!tg'B!tg%BfC!uV0!%mO%!%am%55f?O2S56!&A~$!sD$55fAO2fBO2S5!&$%&<Q57!%vw+Q56!%n&;!s+e!%nl6E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!%oD'3rQ3lQ1K!%ny'p+01PQ1Np,1jQ1OQ2I!%oM%P!%o='P!%o=$8f9f:f;f<f>fEfGfjfnfop+01Np+01Op,2HjOJ!%oQ$!vx1!%pW&OO1O2S58!t0&!s5&9Q!&76&2NQ58O2O2ei2M3H!%p5%Mi2N2H9!s2$Ni2O2H8!s2$Oi2P2H7!s2$Pi2Q2H6!s2$Qi2R2H5!s2$Ri2S2H!#4t$Si2T2H!#5-$Ti2U2H!%ps$Ui2V2H!%pN$Vi2W2H!tF%Wi2X1H!s1$X!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!%ph$PQ2U!%phi!#5Y2!#wK$3!%Kt-!%?R$K!%KJ%S5:Q3:O2!#wl+!#UN8?Q10f4O2f2!&&i+S5;f1Q3@O!#SlD!#;'EXQ4v!#:/%!%|&$UO2S5<!#Gh&5=!#Bhd!tUG[Q5<O3S5>!#D6/!#=\_!#=N%!sr'S5?!#Q#:6!#Q#$!#<]P!#<U$!#;I9!&CI+f1O2f2O!&C?$S5@!#7B%!&BO'f!s@%f5!#5R-3gf5O2f6O2f7!%{rME!#3Z'1;Q1[Q3hO2Q1X!%{k+!%{[0<f^fqO!}p%:!|]dQQ2T!|]jQ3|Q3~Q41Q42Q!%tw%jQ3mQ3oQ3pQ3qQ3sQ3tQ3uQ3vQ3wQ!%wH$45Q46Q47Q48Q!%sjL!s%%!}h2!%J3+!%JP$HO2S5!%s:&4B!}|&!%JE&5B!sf4P!s/&!s[,CQ!%r/$!s[+C!s[&!s/+!%r15\!sm4B!%Kk35D!so'B!sx3!s/,!sJGB!sJ~!sJ<D!sJj!urb!sJ~!sJ[!$1V~!$1V<!#hN>!s+$4_f=!#:'+!#h['4^f=!#:N%<O2!#hS:!s60!sV'=!sV%!#hb4!t#%a!t>0!#ho&4`!s=/!#he$!st$7!st%!#hPY!#ejS1A!#Ai$EQ3MQ!#g:~!#g:75Q4!&W%$5F!#g:h!#fe+Q!#f`\5E!#=V'!#<_8?!#f`_!#f3g!tr+S5!sVB5E!#f325H!u2]!#ej^5FO3Q5E!#ejd!#e=D!#dh,5G!#dh{!#q#-EO2S5I!#b5R!#ao$5I!#[?5!tv9!#FOEY!ub~[!#H5&^O2O3S5J!ub$!#sy,1\O1S5K!~3%L!#\IH!#4:&!s]'M!s{$[!v2L!#I9D5H!sjD!usFL!#^p$5N!wz$M!#I[3!t$V5L!#JO9!tt]!#`w05I!}&&S5O!#`J'5>!t>h`!sr$O!#L[I5?!v%BN!#b5M!#LZ[F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Li2Y5__x1!&K%$Yi2Z!s5$!&K&$Z!#MJ9!s%=!#af'9Q1<f<!#af/4|Q54!s2'!#aE+;O2f@!#`r'!#a;$53Q1~f<!#a4/!#`q-@!#`q$P!#`q'AO2f=!#`q4PO2Q!#`g'?!#`g5;Q1<f=f<!#N}$!s6&7f8!su&2!#P-/8!#a~$!&mD%!&MD,9!#`~09Q1^!#^,$Q1;fC!sE'~Q13f:O!#_7,C!s=$fCfA!t:,f?f@O2f!&`H$fF!#_+$!#_M+Q55fE!sF'!#^|'!#_e$U!sl/!#_t%Q!s]'QfFO2fG!#`H6@!&Nq$AO2S5RfBO2f!&m&&<fCfDO2Q5R!#`+}!s+/!#`8fY!s+$Z!#Sh'!#`D+hQ1b!#`5&!#`B%fQ1c!#`B:5f6f7f8f9f>fGfHfIfRfjfnfqfup+01Bp+01FON!#TD$!vs&59!&o5-!#_w%!sH$M!s+$!sT%O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!#_/dRQ2S!#_/y1!#TH4CQ5:!#RY%!#^|;!#^`$!#_/35O2f5!#Jj,3!#J_-!#JOB!#>wE!#7D?!#>$-TO2S5S!#9:J!#_G`5SQ3Ug017l!v#$L!#?g&m!#?g$T!#9tI!#Bd@yQ3UQ!sr-!#Im87!#_N+!#9t_!#9265@!#3b%1!#5~$5O2Q3fQ1;f7Q1kf6!ug%!#4T34!#4T$!#_T%Q1kf7!sP&f9!#4J?!#3ZB!#_l$!&yS%!#_o$j!'50&!#_u:Rf^fdO!#_q$!#_w`3x!#SX$!{?$1!#lj-IQ1>fxO2S5U!&}H+5V!&}H-5!'$|+!#4+$VQ1P!sD&R!sD8!&|z+!sD7!#4h,!sD6!&|t/!sG&2SO2!s$'eQ1vQ30Q2Y!xX%O2S5Wg018OS5X!xn'CQ1DO4Q30Q5WQ!s=,PQ1R!s=6XQ1[!s=6cQ1g!s=6n!'8Y&Q3<Q5W!#Z1-Q!vc,3e!''q%!s9/i2[2F!wf%[i2\2F!#AG$\i2]2F!#|3$]!&zp$n20110!s#$12!s/&!s^$Xi2^2B!#|}$^i2_2B!{v%_!s^+0!s^50!s^$`2B!|P%`!sR'1!sR<a2B!}&%a!sR+1!sR;b2B!}\%b!u2?!sR%c2B!$#w$c!sREd2B!#DP$d!sREe2B!vj%e!sREf2B!w2%f!w2Eg2H!&ja$gi2h2Hc!s2$hi2i2P!w>%ii2j2P!vv%j!vvEk2P!vv%k!tvEl2P!vv%l!wJEm2P!vv%m!sREn2P!vv%n!sREo2P!vv%o!sREp2P!vv%p!sR?!vv%q3Hne!sS$qi2r3Hc'!s3$ri2s1c!s1$so").
Qed.

Lemma dw_frame : forall c q, (c = 0 \/ c = 2 \/ c = 1) -> 0 <= q < NF c -> (c <> K \/ q <> pos) ->
  disjoint_from (sm_W K FSB pos usp) (frame_addr FSB c q) (fsz c)
  /\ disjoint_from (sm_W K FSB pos usp) (shad (frame_addr FSB c q)) (fsz c / 8).
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#&>np%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g000NS11g00KbS12Q10f1g00L<S13O3Q11Q!s;,4YS14g0057S15g006AS16O1O1S17O3!sO'Q14Q!s=$3O2O2g00;MS18g000hS19Q13f1!s=$RoS1:!s~$AbS1;f2O1O2O2Q!t[$Z:S1<!sx&3g00<ES1=p,1k!s~$1Q!sC+2g00>ES1>g001DS1?g00>eg00@Ep,2Σ!sZ$2O1S1@p,1jO2S1AQ1;Q!st+1S1BO2S1CO3O!tg%9_Q18Q19Q1?Q!sv$1ag003>S1D!sy$!s[%Eg00;hS1F!uf$5!s%'!v-&GO1S1HO1S1I!t9,2O2S1JQ1IO2S1K!t,$E!sd1!s%5!sj$L!s{%MO1!s$/S1NO2S1OO2S1P!u%'O!u%%<e!t&$!tH+S1QQ1CO2S1RO2S1S!uX-R!ww+2S1T!tdI!s%&g005\S1UQ1G!ti1!tw3VO2S1WO2S1X!tH'Wg00C=S1Y!tw/Q1CO3S1ZO2S1[!tr-Zg00D`S1\!w~0]O2S1^!u$PQ1U!s/4!s5+!s8%!x0&_!u2'`!uO=!s$/S1aO2S1bO2S1c!u1%g006fS1dQ1EO1S1eQ1dQ1ZO1S1fO2S1g!uW-fg00F<S1hQ1]!y7&iO2S1j!sZ$bO1S1kO2S1l!s}%8@Q!zK0mg00FYS1np,3usp!v'4U!s+'!uS&oO1S1p!u3/qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2!u,$PQ1yQ!~5$G6S1zg00HZ!x5-EQ1C!tZ%O4S1{Q!xU$f6f5O3S1|Q1\f6O1O3Q1zQ1{!uZ$|O1Q1h!s@&!uy$O3O2f0!t9+Q1SQ1x!s/$!s[%!sy$:f9O3S1}Q1\f:!sy2}!sy+:!sy2!sp+XQ1w!sy3>f=O3S1~Q1\f>!sy2~!sy+>!sy2!sp+[Q1v!sy3BfAO3S20Q1\fB!sy120!sy+B!sy2!sp+cQ1u!sy3FfEO3S21Q1\fF!sy21!sy+F!sy2!sp+gQ1t!sy3JfIO3S22Q1\fJ!sy22!sy+J!sy2!sp+lQ1s!sy3NfMO3S23Q1\fN!sy23!sy+N!sy2lQ1sg00J7!#9v'!yq-3O3S24!s@77O3S25!s=4!#:,&S26O2S27O2S28g01Co!}7'3!#5r$29Q1:Q1CQ1BO2O2S2:g018!sL%:!sL$EO2S2;!s7$!t3%>!{Q$NO2S2<!ti&=!s|%g01:]!sX&>!t7'bQ1mO2S2?!sJ+<=S2@Q1eO2S2A!sM'kQ1?g01=VS2BQ17!u9$`O1S2!tt$DQ2@O2S2!t%$F!sZ$1!t+'eO2!sh'E!u:%G!s{&2E!tJ&H!#3z&mg01>3O2g01?TO2S2IO2S2JO2S2KO2S2LO2S2MO2S2!uV$OO2S2P!~]%2;Q2P!xZ3UfTO3S2QQ1\fU!xZ2Q!xZ+U!xZ1!sp+2=Q2O!sy3YfXO3S2RQ1\fY!sy2R!sy+Y!sy2!sp'2>Q2N!sy3]f\O3S2SQ1\f]!sy2S!sy+]!sy2!sp'2?Q2M!sy3af`O3S2TQ1\fa!sy2T!sy+a!sy2!sp'2AQ2L!sy3efdO3S2UQ1\fe!sy2U!sy+e!sy2!sp'2FQ2K!sy3ifhO3S2VQ1\fi!sy2V!sy+i!sy2!sp'2GQ2J!sy3mflO3S2WQ1\fm!sy2W!sy+m!sy2!sp'2HQ2I!sy3qfpO3S2XQ1\fq!sy2X!sy+q!sy2HQ2Ig01JfQ1EftfsfrfqO5Q!|]&W!t&&tfsO3S2Y!|2&?Q2YQ1\ftO1O2!#?+$g01L!{N$Z!#Ea$!sf1uftO3S2[!sf,[Q1\fu!sf$2Z!sW&!uC-vfuO3S2\Q1\fv!uC2\!uC+v!uC1!t@/wfvO3!t=+!s:%xfwO3Q1\fx!tF+g01N6Q1EfyfxfN!s\$6!u3'!#?\$Y!sD&O3O1S2]!u8,]!tS&y!tS'2Q1k!us/!sf-zfy!sf%^!sf,^!sf&z!sf1!v$3{fzO3S2_Q1\f{!v$2_!v$+{!v$5!tM-|f{!#Hr$!v,'!s?'}f|O!#9C+}!tX1g01ObQ1Ef~!#8a'f}Q1Cf|f\f{f[fzO:!#6?&!w%'~f}O3S2`Q1\f~!t@%Z!tE&^Q2`!#LF$1QPQ1Ep+01@!t$,~Q1CfTf}f]!t-%O;!t&-!t~&!sY$f~!vi%a!u+%!s:$!u/-f!t=&jQ2a!t=&SCS2b!sQ&A!sQ$g01A^S2cQ17!s;$!#;Z'!s4&!#O#-!s9&!#Nf'!s6&!#Ni+!t=$3Q17O2S2df~!sM,B!sp$g00MQS2eg00N8S2fg00NPg00O0S2g!#PX$OPS2hO2g00Oo!#Es&2S2ig00QMS2jO2Q1:Q1=Q2iO1S2k!s1$j!sK%lg00SKS2mQ2hQ10Q2fQ1=Q1:g00T0Q2iQ2kg00TRS2n!sE$kO2Q2j!sh'Q!s<%!sv+O<p,4HlenO4S2oQ2lQ2e!v%&2hp,1!sr$lS2pO3S2q!s@3UKS2rQ2rQ2pO1O1S2sO3S2t!sJ,!sB+3S2uO2S2vO2Q28g00UjS2wQ2qQ2vQ24Q27Q!uH+!sd$O1!uM$2Q10O1Q2hQ2hg00VR!#@C'f1!sI$f0!|3%2Q2hf1f0!wF$Vo!s1$2O3i201ypB0120i211x!s1$1S2x!tl$!#A1'!v4'!#Ol'2yQ2pQ13!s@'3O2O<Q2wQ2tQ2uQ25Q26!u$A!t03yQ2sQ17!sw'7!sw%!shR!vl%!zL'!sr'!#QL&O<O6O6p,2HkO4S2z!w0%WRS2{!#Ci&!zy%!u^-|Q2{!y0%!sB'!z$+}!sA$!z@$~!sD&2kO2S30g00X7S31!#CZ'3!{|+E!|/,N!s1+2<O2pB1000!s+%S33g01A6S34!v1$CO2S35!#Dj&7O2S36!sa'C!{s&3Q2D!sl37Q2dg00M5S38Q!~=$Q2Cf1O3pB0000i222Ha!xa$2S39Q2dQ3!#FF&!ss0!sF$:Q31Q1AQ1BO2S3;!u<'A!uG,BO2Q29!tQ1<g00XhS3=!#QF'3>!sV']O2S3?!s4'!sB$@!s4'iO2S3A!sr1BQ3=!#4f%M!#59%!sU'!s;'O2Q!sj,!#5f&O!#5f'!sv/g00fiS3Cg00`YS3DO1g00gIS3EQ!s3&heS3F!z'$g00iCS3G!s3'lOS3Hg00jES3I!s;'k0S3Jg00kOS3KQ3Kg00koS3Lg00m3S3M!#52$nhS3N!|B'S3Og013CS3PQ!s<&!xL$QO4g00oKS3RO7S3Sg014MQ!t9&Q3LO2S3Tg014of0f2Q2ng015aS3Ug016AS3VO2Q12Q!s6%af0f2O2Q3VO3dg017M!tM%f1O3O4S3Wi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q2df0i267__arith!s<$6S3Xi276__sat9!s9$7i287!s6$10!s7$8i29!s7&1!s7$9i2:!s7&2!s7$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=5cstr!sh%=i2>!s5$!t0%>i2?4cstr!s4$?i2@3Hk!sA%@i2A5Hlen!s5%Ai2B1E!{b$Bf0O1!#:~/B!#:~1B!#:~0!sP-C!#P;$3Y!s90!#P7'3Z!vK$!sC,D!sV&[Q!#9D%zQ28Q!#4-'!#3u,2}Q2~Q30Q32Q33Q35Q37Q39Q3:Q3;Q3<Q3>Q!{x/!{K'S3\!{{0O!{{:Q!{{8S3]Q3X!x,%!wz%!wo%!wd%!wY%!wN%!wE%!w<%!w4%!w,%!v|%S3^!vz/!uu-!v:,_Q!sK/n20010!s#$211000!s'$i2C1H!sK$C!sK=O3!#4c&B!#@P&O2O2!w%l4!s|&LO2Q!#6w&!#3v$!#6y'!tG'N!vo3!#6S%!#B:'O!#6}+!#6w$!#6t0!sn'O!sn0122!xW,N!#5Q6N!xT:P!xT8!#48$`9S3`Q3Dg01BBS3ag00clS3bQ10Q2pO2S3cg00aES3dg00b1S3eQ10Q3cQ!sJ&sO2S3fO3g00dUS3g!w;$3CQ3DO1O3Q!#6G,GS3hQ10f!ts$!#6D'iaS3i!#5++JQ3K!s%$LQ!s=;Sg00okS3jQ3KO1!sM:g01Sd!s?7O5Q!s`+H!t/9M!uX$OQ3Pg00m^S3kQ10Q16O2S3lO4Q3RO7O8O8!soP13jS3m!s7$N!#?w&MO1S3nO2Q3lO3!t#&S3oO8Q3TQ3W!|T$!#5Y$!#5N$5i2D4__x1!yL$DS3p!wI$!yR,f2O2S3q!xU1!x{%FQ3nf1!yh2DS3rf0!z0,PO2S3sf!sK$2126!~bGi2E!#7C%5!s7$Ei2F!s7&!sf%F!s+$!#3+;!s+$C!{/0AO1O2e!#5tsK!|C7K!|C:M!|C9!{@&!{>'Q!#>Z%!{7'!xyCg00nAS3t!xs'IO2S3u!xi&!xd;!#Cz&!sS$vf!#:Z$6S3w!s/$!#7I_O4!un3A!un+Q2b!#C6$!#Dd%!#H3+!w^rL!#:T'x!wa0L!wa:N!#:T9y!#:Tg!#9?0!#I~-3zO2S3{!uv`4!sz1Q36Q2|!xO&3z!#9,<!#Uk+!#9183{!#8w0!w-/\Q3]!z+$0Q3`Q3DQ3aQ3cQ3dQ!#7s2rQ2sO1S3|O2S3}O3Q!#7v=giS3~!se$!{i%f1Q!s6&!s<02Q!#8D$2O2S40O4f2!sA'O4O4!|F,!#8RP!#6oBtQ3Q!|d+!#8w?!#7cEQ!#8O%pO2S41!#7N&42!#8NLtQ!#9/9!ta9!t%/o!sW%!~x9!#8V$i2G4__x2!s4$G!xX'6Q3q!yo%f!#4s3q!#8d/2!|Y3!#8j$!s+$Gf!#oc,3zf5f;O!tK%6!|yLE!s+$!#8UH3?!#8FlxQ3yQ!#5|i3A!#CE+C!#It2!#^Y%3YQ3ZO2Q2dp!#^N$!#Fp,3O3!#Fh/!sV$[Q3_!#Jj1E!#K<1E!#GS+!#Jd1F!sP%!#73rQ!#;k6Q!#709S!#;k9!#J[f43!#J[6F!v--!sH/!#J38!#JSTC!#JSwN!#JS1O!#JS'3s!#JI@Q!#JIHQ!#JI<P!x?7P!x?:R!x?:pQ!#DW0RO2!#DTP!s+$!~gO!t|/CO1O2S44eQ44!#il+D!sA%3S45Q10Q1d!y@%0!s[&F!s3&]!#LW$LZS4!#o,$!#j`%f3f!s|$7Q1J!v<&Kf3O2O2S48!sO,47Q1R!sF&T!sF'9!sF1!#l=&?Q1Zf0O2S4:!sP';!sP1f!sP,fQ1hf!#D1$O2S4<!sX'=!sX1r!sX$!$-|$!sI'>Q38O2S4?O2S4@O2S4AO2S4BO2!uW02Q1hf!x>'S4C!u_/2!s:%D!t;-C!u_/!sF&E!sF1!u_&4:!sF'F!sF1!uU&4<!sF'G!sF1!uC0!sI&H!uC&IO2S4JO2S4KO2S4LO2Q46Q48Q4B!#fB&!xF$H!zy$!~o$f1!s:-3S4MeS4NQ4M!sV'!y@'I!sJ%3S4O!sa+4Q4OO3S4PeS4QQ4P!~F/p-0!#<4%!#Ai+!#Ac'f!s/'!#Ai'p!z]%RQ3cO3O3S4SQ3g!#Al-S4T!#JO+!#AZ-hQ10f3O2S4Uf3!#AN+f1Q40!#ASE!#?]=g012`S4V!t5$!#@M$!$6o%2S4W!#KE&VO2S4XO3Q3P!#@0+!#Ag_!t@%!s+&WQ!#RP%u!tR'GO2S4Y!vD%ZQ3uO3S4[Q3P!sX-!th%NO2S4\!#Rt+4]!te'g011US4^!#UL911S4_!sB7f5O6!u2B[!u~0S4`!#C5&!#B\>!#BT$i2H4__x!#:0$Hi2I4__p!#TV$I!ye0!}Q%1!wB$f0!~m,!}e$FQ1I!x~%aO2!#7\%!s?$NO!$Ec$f5!sV,3!sV&4!sB%I!#79$!#CP<!s+$H!s+$I!#{V%?f7f5O2S4b!~z&!$;y+f7fCp+01DO!#8-$!s+%?i2J5heq_a!s5$Ji2K6heq_fc!s6$K!}i$9Q4AQ!}?%!|i%3;Q3<!u|10Q!{z:4Uf4!{p0!|9/4O2S4c!#Ja-S4d!|7aQ!|20_O2S4eQ4XO3S4f!{}|4YO3S4g!#[Q,!#tJ$3S4h!{t$f!zB+i!tF+!{Y9Q!{T:6!{TDh!{T2j!{TM!{L'L4__x4!s4$L!{R7!y|'3!{U7!{O%k!uu,Q1?f4!sP$!{R%6!{R-!xi%l!sS,!{RLL!{X/4b!#;'%EQ1CQ1Qf7fCf{O!#@K$6i2M!#nz$!ui%M!{J%!{@-;Q4@!{@0!#9_%]O2S4m!#9P%2Q1]O3S4neS4oQ4n!{e%g00YYS4p!#v<'4q!$PF'Q!$%L%S4r!#Fj&!sM$?!~@$BQ1h!s\,sO2Q1CO2O3!ul%S4tg00ZSS4u!sK,v!#[y&BO2Q2:!sP'wg00^F!sM,x!sM$!tJ$!#>x$!s4%C!wm&C!#tM$4y!w-'S4zg00^m!sh,{Q4r!u#&4s!u:$!sP'|g00_S!sP,}!sP,1CQ1A!sP,~g00\FS50g00\bS5!#yW+52eS53Q52!yi0!#_i3!#3>$df1Q4U!~kE!|U:!#3&Fl!#3,&!$NW%2S54O3S55!}j$W!#3/'!sq@g!},0O7S56!~A+56!}6O!}-%S57!v=0!#D,'0f!tp$8f!|]$9Q4kf0!|i&!#9|&f2O!}=$!sE$l!#gE4!|[5S59f0f;Q1Zf<f>fCO!#fs$6!s{,=f;O2!#G:1:O2f=O2O2ei2N2H!uH%Ni2O2H!uZ%Oi2P2H!#Jn$Pi2Q2H!#x%$Qi2R2H!#cx$R!s+$Ci2S!}[%!s<%Si2T!#9y$k!s6$T!}k4=Q4?!}k0!}L-Q3=f4!#b[$5:!t~$!#3p$5;!#M3-f6!sI&!$'%25=Q4pf5!#=@%!~++I!~+%5>O1S5?!~u&6!~-'IQ5<O2Q1>!s}+@!~,,Q4u!s=$Q2ng00[:g00[`O2Q3veS5AO3!$;O&3Q5@O2Q1:Q5@!#f-&50Q51f7!s{&BeQ5BQ4qQ4tQ4vQ4wQ4xQ4zQ4{Q4|Q4}Q4~Q!|k$!#7Y3!s%:!#G/2!#F~'rQ3|O1S5CO1S5DO2S5E!sJ05CO2S5F!s:'}!#GN%!#b=%S5G!t%<5DO1S5HO2!s?&!sk,fQ4R!sk0I!sk&!s/,G!s/4!sJ>!s\Y!sJ~!sJ4!s8A!#K1&!s$%S5J!s1'!s$O!#Kk8!#fM/4!#Bh%8O2S5K!#fM$!sG06!sG&:O2S5LO4!#CJ-!#Li3<O2f<!#Ct,5!s>&9O2S5MO4f3!t+27!sG&;O2S5NO4!#gj{!#86'U!$]@,5O!#8C$Pg0129S5QQ3O!#Au&5R!#g5I!#NK&!ss'SQ5Q!#E[05Q1o!sB%TQ41O3S5U!#gc'!#E\C!s=9!tlT!#Sm$S5VQ!u\/!tN\!tC@5PQ3t!t3,!#OO,0MS5W!sw[5S!sw'!#GI9>O6S5X!uL{!#lf$5P!#J]2!uGW!#nE$!uG,!utAS!tG0!uV]g01BnS5Y!yh:O6!yjI5U!{H-m!wf&5VO3Q5S!#U7'!trF!t2@5!#VC+!{&%5OO2S5Z!#My&aO2S5[O3S5\!#O6l5ZQ!#Y4S!#EUV5\!uT$e!xmH!}y&oO2S5]!yM$Z!xx+!ujag!st$]!v^he!#GY1!#G#,!s$5!#G9Ri2U4__x!sF%Ui2V4__x6!s4$Vi2W4__x7!s4$Wi2X4__x8!s4$Xi2Y4__x9!s4$Yi2Z5__x1!#k?$Zi2[!s5$!#Zs$[i2\!s5$!#vt$\!s+$I!#B%J!#D@$9!#s@%!s3$;Q1?f8!#;@$^!#M3'5_!sE&:!sR/=!#E6%`!#Db%1:f;!#O',f<f=O2f?!#F'&!#xT%<O!$Y='3f>O2Q1:f>!#He$!sN&5`g01CRS5a!s_'!#FN$?!sx%S5b!#FB$f>f@!t/%!#F5'!#Ir$5f6O2Q1?f;!}$$!#Iy&f<!#UV$6!#KC-=!sI$!#JK$9!t/%!sV+:!#=w$cf=!sD%!#Jr%!sa$5c!u@%9Q5bf:!#U[5!s+S!#V3<U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$If0Q4yQ4s!$k}$p,1jQ1@Q1EQ1kQ1eQ1hf?!#Hl%dQ1ff@fBf2f3f4f5f6fMfNfWfvfzOG!#Mj2Af?O2!#mT4>!#Ip%fA!#Mr%]2H!#Wq$]i2^2H!#`B$^i2_2H!#Nf$_!s+$N!s+$O!s+$P!s+$Q!s+$!#Mx'`!#Mx$!#r+$`!s+$!s~%!#Mt4>Q38!#Mt-!{i6!#E|$!#IT+}Q4SO3S5e!#jE1!#U$6!#D\-5O2S5f!#jG-S5gO!#a4`!#9/-4eQ!#8q$h!#59f5!#`X$Y!#6,gY!$>B$7l!s4$!#jD'qO2O3S5i!t2&S5j!t5+!#9^W!v'$!su-k!#Aq:7O6!#ad$!#7CT!#7;$!#6-<9Q58!#a@%!#3I-5!#35$4!~o%5Q1nf4!uw%!~w'4lQ1nf5!s;$S5lO2f8!~z:!~PC!#ac$!#tU%6O!#ae$m!s6&4f6fAfWfiO!#{,$6!{y050!#K[$O4O4!|-$DQ4L!#a]&df3!#tk,2!s7'3S5meS5nQ5m!#u@/I!sS1!s:+3S5oeS5pQ5o!#u@2J!sJ%3S5q!sa+5Q5qO3S5reS5sQ5r!$$`/3=!#We%S5t!#8i%!|u$u!#XN/!#VR&v!#XN2wQ4p!#Wm'xQ!#X;'7!#X;,vO2Q1>!sj+y!#cB,5zQ4u!s@$Q5AO3S5{!#X-,yO!#X-$y!#z`&5|!#X1%8!sq&}eS5~Q5}!#<e>!#4'0g00bZ!s-%cC!sH$IO2!#Vn,H!#kM$!#Vm&E!#4a,!#Vm-!#5%2!#X'/!#xu'!#X4-!#TP-!#Sm>h!v\$O2f4Q!#Se&!s9$6O2S60O4f1Q!#5JF!#K']TO!#ML@:O6S61!#5#E!th:Y!thVu!#Q<0!#K?I!#G0%HO2!#KG23uQ54O3Q5T!#KGj!v[%!#8<h!wO&4!#9|g5!#I'r!#LX~!#ux+5[!#Mn$!#LcI!#LX$!#Jn'!tkF]!#;pe4!#Mp&Q!#~i&!#K|^!#;_,V!s+$W!s+$X!#JyE!#IL&7!#;;$Q5>Q!#I:0f8Q1?Q4af9!#I&,5uQ5!$kI$?f4f5O2S62f9!#<O$9f5O!#H{,8!#SH$63f:!sF%;f8!#=3+Q1?f9!$#t%:O!$#t&!s<&N!#=9,5^Q1?f:!sQ&;O2O2S64!sm+6!#kQ$!t%%!#I@~!#I@'If!#M4$>f:!#9J$6!#l;%65f:!#I+&!$%K+Q1h!sO&f;f2f3f5f?fBfCfQ!#<f$!$9s$!#I/,:Q1hf9!t%&6O2!$6A-!vH$e!sX$!#HM/!s+$!#H=$?!#?B-i2a6heq_s!$&Z$aQ46Q4EQ4KQ!#>y$!#>O$!#=y$5:Q5=!#oI%5xQ5zQ5{Q5|Q5~Q5}!#m'I!#<DD!#iRS!#ht0!#;R;4cf2Q60O4S67!#Iz'!#Ip$!#g415K!#g&|!#_-$!#bu3!#<JW!sr%!#8m+61!#bU~!#d&-!u+B!#={9;!$+lCY!t50!#`Oi!#]A'S6!sub]!#:I/S69!#:Lv!#OI$!#<K,!sS@Z!#:n/O7S6:!tcDi!#=G`!#R5&4\!#<<%g!y,3!#;C]!sr+!$2X&!#;Azi2b4__p!#_P$b!#4HA1:f7!#^J-8f4O2f9!#^J18!sF$f;Q1:f5f9!#^B,!$%_$!sF$9f8f!$wR&9Q63!#;b&:!#;B27f8O2S6;!$4909!$49'!#8Y&NO2Q5^!sx,;!sM$f:O2S6<!#;L+<!$4T,7!#;QS!#;KU!s+$bf0Q29Q4yQ1B!#;@&!$5<%Q1hf!$#L$S6=fAf4f5fHfIfWp+01Gp+01K!#;A4@Q5dO2!$J2-@!#;7+]!s+$^!s+$!#]&G!s+$!$P2-!#;[%!s+$!#;Q$FQ4J!#;Q5!$6V'3!$6V$6>eS6?Q6>Q5tQ5w!#;k%4p!#QW%!#Qz+8!#Qz+1h!#Q&&6@O2Q1>!s5+A!$'A08!#R%&!#Q~+6AO2Q1:Q6A!#Q~%!#Q{%!#>T&BeQ6B!#=%e!s%+!#=2X!#~p0!#QY>!#<|$Lf;!#}O,!$BQ-!#~P4!#=<$!#~F75N!sn05!s2-!#>+5M!#~0~!v]$LO2S6C!#P}/!#7%+!#5k?V!#Ps+5P!#u1Q!t~V6C!#@+l!sr%5V!#7w'!#>S8=!#a'$!#@D|6C!uDJ5X!wSD!su/!u+G!#?WD!#?&D!#=gD!#=E@!#v_$!#hLg!$KC$!#v_F!#=BoY!s+$Z!s+$[!#=T$!#=LH!s%'5_Q1:!#uD$!#=X&;f<!$>=$!#=X/;!#=X$?Q1:f=f<!#=X1l!#Q~+4O!#Q~,9!#gl$!#Q{'9!#=7&!#QP'!#hB-;!#te$9!sh+5^!sa&Q5c!#Q\~!#Q\1!#sv4!#=I3!#sv/!#=S%f@Q1ZQ1hf!#9p$fBf2f4f5fIfJfXp+01@!$TO$!$e,$!#su-Q6=O!$Bb2?!#sn'!sU$!#=Xd!#sR/!s+$!#=^$GQ4I!#=^5!#=J43=!#hI%!#<X$f6!$ha-6@!wc1Q4p!#=K%!#=x+9!#=x+!#TK$>!#=+'D!#=n09!#=n5D!#=n%D!#=n0!#VG&EeQ6EQ4p!s7&!tD,;!#?>/;!sd'1>!s2&S6F!tK1;!tK6F!tK&F!tK1<!sh&GeQ6G!#?;FQ57Q59f0Q1hf!u?%S6H!#yU%E!yM%FfK!$Ht4EQ6HO!#z15C!t^&fE!yA$i2c3H!%BX%ci2d2H!#pC$di2e2H!xv%!yf_Si2f!#zJ$!$If$fi2g!s6%!$J&$g!s+$!z$;HQ38!#Y3<!$qK+!#4h8!#lr45e!#l\3!#B#167!#l/I!#N?Fe!#8wgV!$fl$TH!uJ$Qg01TkQ1`!u3$5]O3S6I!#iQl!#gi$6I!srJ!#znD!#zA<8!#zA+!#;'e!#eV:9Q58f!#cH+2Df6!#zD+6!s9&7!#9J%f6Q5l!#9C'62Q1nf6!#zc%f:!#9C?!#9'H!#zW/9O2Q2!#8\$!#zZ%Q6@f9f@fKfSfmO!$vX$!$v|:!|<1!#zu-O4i2h2!$S5%hi2i2!$f<%ii2j2!#b|%ji2k1!s1%kQ18Q1zQ3`Q2g!vV%O2S6Jg018OS6K!vi'JQ1KO4Q3`Q6JQ!s=,RQ1T!s=6ZQ1^!s=6fQ1j!s=6r!%}U&Q3CQ6J!#bb-S6LQ45!#|M%!}j%1zQ6LQ1dQ45O1S6M!$z~+D!%8y&6NO3O2e!uQ&1{!si61{Q6MQ!sO&i2l2Z!#5^$li2m3Z8'!s3$mi2n2Z!w?%ni2o2S!#SO$oi2p2F!s2%pi2q2S!#XM$qi2r2S!$9:$r!%_#$n2!%#s$01012!s/$0!t7%Ci2s2R!s^%si2t2R!s^%t!s^+0!s^;u3_H!s_%ui2v2B!$;#$v!s_?0!s_$w2B!$;a$w!sR'1!sR<x2B!$<C$x!sR+1!sR;y3_H!u4%y!ul?!sS%z2B!$g{$z!sRE{3_H!s3%{!sSE|2B!v4%|!sRE}2_!#3S$}!wmE~2H!%X5$~i302H!|]$30i312P!w@$31i322P!vx$32!vxD332P!vx$33!tvD342P5!sR$4!wLD352P!vw$35!sRE62P3!sR$6!sRE72P!vv$37!sRE82P!xw$38!sR?!vv$393Hne!sS$9i3:2Hq!s2$:i3;3Hc'!s3$;i3<1!s>%<i3=1c!s1$=o").
Qed.

Lemma push_munch : munch ([(FSB, FSB + 0xb09000)] ++ [(shad FSB, shad (FSB + 0xb09000))] ++ [(l_ACEIL L, USTACK_TOP)]) m m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#%d<p%1p%2p%3p%4p'2g009_g00;MS10g000hS11g001DS12Q12g001ag003>S13p,2ΣO1O1S14g00;hS15g004YS16g0057S17Q!s%$g006AS18!sS%9O1S1:O1S1;g00<ES1<p,1kO1O2O2S1=Q1;O2S1>Q12Q14Q16Q!sn'!s%7:O1!s$5S1?O2S1@O2S1AQ10Q11Q1@!u7%<e!s|$!tB+S1Bg00>ES1C!sG%>eg00@E!uU$!sK$2O1S1Dp,1jO2S1Eg00Ab!sg,1S1FO2S1GO2S1HO2S1I!t@'2Q1H!u6$8!t7%J!uII!s%&g005\S1KQ!vP%LO1S1M!ud7!tS%NO2S1OO2S1P!tN'Og00C=!ue/Q1GO3S1QO2S1R!tu-Qg00D`!uK0SO2S1T!u$PQ1K!s/4!s5+!s8%!xr&UO1S1VO1S1W!uH;!s$3S1XO2S1YO2S1Z!u1%g006fS1[Q14O1S1\Q1[Q1QO1S1]O2S1^!uW-]g00F<S1_Q1S!yw&`O2S1a!sZ$YO1S1bO2S1c!s}%8@Q!{G0dg00FYS1ep,3usp!v-4K!s+'!uV&fO1S1g!u3/hO2S1iO2S!y\%kO2S1lO2S1mO2S1nO2S1oO2S1pO2!u,$AQ1pg01UIg01VeS1qg00O0S1rg0000S1sQ1sO2S1tg00`9S1uQ1tg018OS1vQ!sD$!w~$YO4g00fiS1wQ1tO1S1xO3Q1qQ1tQ!sZ$Q!sU,\Q1bO4Q!sH%!sB2dg01?TS1y!sG&O3O3S1zp,1mp,2m'O3S1{f!u-&!u7$IQ1oQ!s:%!s1%0Q1PQ1n!s:&!s1%0Q1RQ1m!s:&!s1%0Q1ZQ1l!s:&!s1%0Q1^Q1k!s:&!s1%0Q1cQ1j!s:&cQ1jg00J7g000NS1|g00KbS1}!u5$!{>&g00L<S1~O3S20Q1|Q!sE1!xE'!x3%21O3S22!sJ78O!sB$3O2S24O2S25g01WBg00HZ!sP-4Q1G!yG%O4S26Q!vN-Q1sg01XeS27Q1zf0!xd$g00Z:S28!zv'4f1O2g00RoS29f1Q1YO2O2O1Q10Q!sL,\f1O2Q!sG%b!sG7d!sG-y!sG%g00M5S2:O2O2Q27Q26f2O2f!s\/4f3!s\%3!tF<4!sG%4!tF<!sG,!tF&Q!tA&!so25!sN%5!so<!sG,!so/!u0&6!u02\f7!sU%7!sv<8!sG%8!sv2!sL29!sL%9!sL/!tB&:!tB2df;!sS%;!sS/g00LZS2;!sO-=f=!sO%=Q1>!tk7H!sG-J!sG%S2<!sJ1Q!sJ-T!sJ'=!sJ1]!sJ-a!sJ'>!sJ1i!sJ+!ze&!sM&?!v,$S2@O2S2AO2S2B!zG$MQS2Cg00N8S2Dg00NPQ1r!{1$0OPS2E!sK$Oo!#67&2S2Fg00QMS2G!t6$Q1<Q2FO1S2H!s1$G!sK%Ig00SKS2JQ2EQ1sQ2D!sD$9g00T0Q2FQ2Hg00TRS2K!sE$HO2Q2G!sh'Q!s<%!sv+O<p,4HlenO4S2LQ2IQ2C!~J&2Ep,1kg00TlS2MO3S2N!s@3UKS2OQ2OQ2M!~d%PO3S2Q!sJ,!sB+3S2RO2S2SO2Q25g00UjS2TQ2NQ2SQ20Q24Q!uH+!sd$O1Q1<!#3U$O1Q2EQ2Eg00VR!#3h'f1!sI$f0O1O3!sZ%f1f0O3g00Vo!s1$2O3i201ypB0120i211x!s1$1S2U!tl$!#4+'!v4'!#@v'2VQ2MQ1~!s@'~O2O<Q2TQ2QQ2RQ22Q23!u$A!t03VQ2PQ2!t9'2!wB$!shT!vl%!#6U&!tk'!#Ak&O<O6O6p,2HkO4S2W!w0%WRS2X!#6d&1Q1~!u^0YQ2X!y0%!sB'!z$+Z!sA$!z@$[!sD&2HO2S2\g00X7Q1EQ1FO2S2]!sb'EO2!s1'F!s1,GO2S2^pB1000!s+%S2_g00Xh!#?F'2`!sS'S!s^,;!s1,`O2!sf1ag00YYS2b!si,c!}b$!y4%;Q!#:V$dO1!s9'SQ12Q15!sB$`O2Q1C!sa,eO2O3!t%'fg00ZSS2g!sF%Q2Kg00[:g00[`!}O&!tk%eO3S2h!~}'~Q2e!sE%2e!s}&iO2S2jg00\FS2kg00\bS2l!tE,meS2nQ2mQ2b!vk,o!u=-F!u=&p!u=,E!u='FQ1_!s\,qO2!w/$!u=,rQ2g!sF,s!u-'F!#7`%^!s7$G!s7$!v{'S2tg00^F!s],u!sL$!tU$!s]%!s4%G!w`&G!s?$S2v!sh,wg00^m!sh,xQ2p!u2&2q!uE$!sP'yg00_S!sP,z!sP,1GQ1E!sP,{Q2kQ2l!sQ,|eS2}Q2|p-0p-0!sX$!s%/ug00`YS2~g00aES30g00b1S31!#6|$bZ!s-%cC!yB%O2g00clS32!tt$OQ2PO1S33O2S34O3Q!s^$Q!sD&PO2S35!s4'MO2S36O3O3g00dUS37O2S38Q1uQ2~Q30Q!tB'eAS39!s1&jS3:!s1%fKS3;!#NU$2Q!t:/!t/+!#6=%2S3<O3S3=O3Q!t2%>!t2'!t;+>!s/48!sJO!s\G!snAwQ2~O1!#Fm$!s$Ag00gIS3?!sW$g00giS3@!v1%hGS3AQ1sf2O2f1Q!s=$Q!sC+eS3BQ1sO1f4Q!sM%5O2S3CO4f3Q!sA&O4O4g00iCS3D!s7$g00iaS3Eg00jES3F!s;'k0S3Gg00kOS3HQ3Hg00koS3IQ3EQ!sL&Q3GQ!sB$Q3Ig00lOS3J!sB:m3S3K!tu%m^S3L!yr$UO2S3Mg00nAS3Ng00nhS3OQ!#9H%S3P!ty$oKS3QO7S3Rg00okS3SQ3HO1g010MS3T!t?7Q!tV9Q!tQ$Q3MQ3NQ!tR&gO2S3UO4Q3QO7g0111S3V!sc7f7O6S3WO7O8Q!tQ&!v%:!s=<!tc@P!tc$M!tX&S3X!t4,!uZ:!tu98O6S3Y!t;BU!t;0!uJFg011US3Z!uOV!w-%!#Lz%2S3[g0129S3\Q3P!tO&Q!t#X[Q3\Q!yF%2!t$$]!su+!s^K!#YH+3^!v',7!v'EBnS3_!t39T!vB\8O2S3`g013CS3a!s<'K!tq+b!uVIbQ3Ng012`S3c!s7$`!ud'XO2S3dO3!ua,6!ua,!uEn!tE&g013jS3e!s4$!tP%;O2S3fQ3[O3O3S3gQ3aQ!uNO!t&'gQ3f!u>0O8!s$%g014M!sl,IO2S3hg014of0f2Q2Kg015aS3ig016AS3jO2Q1}Q!s6%af0f2O2Q3jO3dg017M!u'$~f1O3O4S3ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__p!sl%:i2;4__p!sl%;!#=z8!#Sq$~O2S3l!#@#$f4f5O2f6!#?q&!#A#$f4O2S3mQ10f8Q29f6f5!#@~+!#W{'!sr%3S3n!s9/2!#Jw%!sF%!#Wp&!#TA&11f3!#Sq,2f3!z<$O2O2g01CRS3o!t4'!#DO$2f4!#EV$!tQ%S3pf6!se%6Q12Q3p!yR$!t,$!sa'!s+>125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f!#Cq$v!#Cq$fN!#Yg-f4f5f?fJO;i2<7__arith!xE$<!#T2/M!tt%M!#T2'ei2=2H7!sQ$=i2>2H6!s2$>i2?2H5!s2$?i2@2H4!s2$@i2A2H3!s2$Ai2B2H2!s2$Bi2C2H1!s2$Ci2D2H0!s2$Di2E1H!s1$Ei2F6__sat9!s6$Fi2G7!s6$1!sR%Gi2H5cstr!sm%Hi2I!s5$!sD%Ii2J4cstr!s4$Ji2K3Hk!sA%Ki2L5Hlen!s5%LQ2;Q2<Q2BQ!#Rf%WQ25Q!#MP'!#M?,2ZQ2[Q2\Q2]Q2_Q2`Q2aQ2oQ2rQ2sQ2tQ2uQ2wQ2xQ2yQ2zQ2{Q2}Q2|Q2cQ2fQ2hQ2jQ2nQ2m!#F>:Q2!#Dk+!#D8+33O1S3qO2S3rQ!#D9,!sX5r!s/'4Q!#Et$!sP&t!sP'!s/+s!s/4t!#CO6S3uQ!#C5%!#Bq-!s+'!#Br%5Q3CO4f2!#Bh+!#CH+AQ1s!}C%v!#C10Q!#C+%!#?QRR!#>|C!#AXE[!#7>'!#A,_!#@XDY!#=HD!#@=PQ!#=3t7Q1fO1S3wO2S3x!#:VZxQ3dO3S3y!#<q7!#DfVc!s+-`Q3[O3S3zQ3^O3S3{!tu$!tH+!#<q$NO2O3S3|!u3+!tLe!t&+?O2O3!tC$z!t,4!wXnz!wEU{!#>j5O8Q3hQ3kpB212!#6s$!#7,$!#<u$!#<m$6!#=7$!#=/$!#=#$!#<w$!#<o>!#<e,2!#<e/!#<[,3!#<[00Q11f6!#i^,2f6!#C8%}!#;=/!#;u$Q12f3!sT$!#FB'Q12f7!xN%!#W#$2f8!wY$Q12!#>>$!#=2&Q12f5f6O2S3~!#iX,2Q3~!#^n,!#<ZI!#<`Y4!#<`%GQ1Bf7f8fJfafeO<!wG$!#<Q-H!#<Q,!#i<%e!sK$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#<4$I!s+$J!s+$K!s+$!#;5$=Q2A!#;5~!#;5HsQ!#9TG6!#9T=vf3!sT5AQ1s!xq$40O4!#9a~!#9aG!#LY'K!#{B,41O1O2S42!}r&S43Q3Y!#:%~!#S[:9O6!u=A42!#Tm044!#:D~!#:D6!#:1$[O!#RaJNQ!#9{s`Q3bO3S45!tY$y!#9Wg|!sr$`!#9D~`!vXT45!vX-S4!#9Gci2M4__x!s@%M!#9UD!#9X06O2f7!#9X19Q29f7!#9X7!#|z'!#9N7!#Nu%!#9A$X!#9A0NO2!#9h$!sp$5!#N_-f5f7!#9%rM!#Ni;4Q1FQ1SfNQ1Q!#92%Yf]O!#8_$!#92-Q!#92,T!#92~!#922>Q2@!#92Y!#8f2!#9DF!y=<!s%9!#MY9!s%A3qO1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=!$3j%4>O1S4?O2Q39!t1$:!s+$;!#]a&4@!tD&4=O2O3S4A!#ND&4B!tm&!s/~!s/'!ux24:O2S4C!u%&!tq,8O2S4D!#P7+4E!so'E!t2=E!s/E!tM39O2S4F!s:1!t>$G!#Q^/4H!sf3!s[,rQ3<O3S4I!sS+J!t_F!sw4!ux+4CO3S4KQ4D!sw+L!s\'J!s/XL!s/4H!s/4!sJ5!t:b!t$+!u{>J!sSO!x1:2OQ4?O1O2Q!{7-M!s['M!sv=M!s/~!s/3!xn=!yCP!xw~!xw~!xw{!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb~!vb<!tp~!tp~!tp~!tpP!$0GL!s$~!s$~!s$~!s$~!s$~!s$T!#_E>!#^u/=!#^u%=O2O4f4!#_R,2!sV1!sL$9O2S4Nf=!sM-=!sG0;O2!sD/O4!#`C-!su48O2S4O!su05Q40!$7C$!sT4:O2S4P!tK><O2f7!tK1!#a:\!#`pB!$1b,S4Q!#Zd+!#_9B\!#\I&!#aV$WO2S4R!s4'!v~$SO3S4T!#Z,&!#aOZ!tbK!#rj'3w!#Q~$U!uR0!#bw\!#dsC43!vLEa!tX-!#dS~!#dS9?O6Q!#c~I!#d=O4Q!#b}-!u{@T!yI-!$3=$MQ4UO3Q42!$2L+!tmE!#a|VPQ!$6q/V!y6%V!#b4'!vR9@O6!#dPE!#gdP!tu@f!zo16!{^PK!$Gt'!w+2fQ3bO3Q4V!w+O!$=JV!|~1!sj_!$>'I!sS%!$=s-S4W!uQD!$#dsMO2S4X!#lQT!w~+L!zN%Y!#i/,!u<C!u^F!}C@5Q3aQ!t@+!sraX!#lu9!}ws4S!v|H4S!$,h1!t`+!#l{-!s$3!$#T]Mi2N4__x!s@%Ni2O4__x!sH%Oi2P4__x!sP%Pi2Q5__x10!s5$Qi2R!s5$!$>=$Ri2S!s5$!$>>$Si2T!s5$!$?,$T!#n9G!s%9}Q1sf4Q1~!$=m'7Q12f;f4!$Y-+!s?&5!sL/>!$>[$4Z!sI&!#mg$!$X`'f7f9O2Q11f9!$a^$!$?g07!sN$fAQ29f:f8!#oU-!t+$8!t9%!#oJ+!$XP$2f?f8O2!$[4$f9fAO2f;!tv/!$\d%f@O2fCO2Q2d!sj2f>!$^0'f9O2fB!sd/!$@t&<!u_&!s6,!$A+,<!$A+0S4[!#pg%@!$l\'fA!#qX1|Q4Z!su,>!su/>!$A{21Q12f:f<!u8&11fCf;!$+0+~f?!t4%?f@!$+H+f=f>O2S4\Q29!uY$f=f?!#r7R!s+S!#rgHN!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!#s92iQ2^Q2qQ2eQ1DQ1bQ1\Q1SQ1G!$C1,Fp,1jQ1`fNQ1]f2f3f4f5f6f8f9f?fFfOfQfUp,2HjOL!}g$!#sh-]!#sh,a!#sh~!#sh2?Q2:!#sh~!#sh4!~`CuQ!#o;5<O2S4]Q4K!#j-'^!#TJ&^!sY:>O2!$B@,5O!#o`+_!sX:;O2S4`!#ot&GQ4I!s[-a!t>'a!tG3!s/,!t#5!#oh']O3Q4C!st+b!st4!s/Pb!s/4!tI4!u?,D!#rV0c!sk=!t[b!t$+!v85!s\5!sS>!s/5c!sn=!sS>!w'tc!t1=!vb~!vbX!tp~!tpd!#_1~!#_1~!#[%?40!#Zh8!#[:%:!sM'Pf:!#ZJ@AQ1sf7O2f:Q4N!#Z5,4Of5!s`1!#Y]v4S!#M11!#O>GU!#O1+4RQ3b!#N~N!tsZN!ts7T!sr\U!#O-K!#Xmi!#JcBN!#Jc-!uVB!#Uk8<!$>lB!$kF$!t5+!#St{!#PL$VO2S4d!#T#d!sj&!#T#H!sS&!#T#0e!#T#~!#T#741O2S4f!#T#ZLO2S4gO!#SzMe!#S-`fQ3ag017l!tY$!$l#'hO2S4hO3S4iO!#T=e!$A%$!uO+!sra!#f_-:O2S4jQ4h!$U\%`!t0g!x,%4j!srK!#a4\!$VPN!}t-!t`,!z}m4i!zrU`!zg-!#Wht!#W`$!#WX$!#WP$!#WG$!#Vr%!#J~C3n!#RH%9!#R7$3!#Sx,!$X@$!#V3+5!#of$kQ11f:!#V665!#V6$=Q29f;f6O!$nt5:!#Tk1:!#St-:!$nq78!s~$4k!#Tb-4[!tS&ef6!}?$!#T:$7f=!#TS'=!s>$f8O2Q4\!#TN+<!#Pg$<f=!t1,Q1ef;!sU%!sE+;!#TLt!#T@`:!$H;$1D!#Sn0yp,2loQ1d!#Sy%fN!%C1$f2!$p:%BfOfPp,5Husp2p,4Huspp,3Hlo!#T+$!#R{$!#T+-i!#T+'!%C|-!#T/~!#T/%k!#v0&O4Q27Q!%Pr2=Q1>O4!s=4HQ1J!s=6QQ1T!s=6]Q1a!s=6i!%NF&!%Qt'O3O3f=O2e!%IH%=O2ei2U2_H!|j$Ui2V2X!#`p$V!%BY$n20010!s#$12!s/&!sF$Ei2W2X!#aS$W!sR'1!sR<X2X!#b6$X!sR+1!sR3i2Y2H!%Ca$Y!s+$1g01ZCQ26Q1zO2ep,2MUO6i2Z2Hc!v~$Zi2[2P!#3C$[i2\2P!#3U$\!t_21!t_5]2P!#4/$]!u_+1!sR;^2P!#4a$^!u32!sR6_2P!#5;$_!sRE`2P!w3%`!sREa2P!w3%a!sREb2P!w3%b!sR?212Eo").
Qed.

Lemma dw_grant : forall i b gn a n, (i <> 5)%nat -> nth_error (startup_grants L) i = Some (b, gn) -> b <= a -> a + n <= b + gn ->
  disjoint_from (sm_W K FSB pos usp) a n.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_stackmalloc ()) [] "#%O6p%1p%2p%3p%4p%5p'2g00OPS10g0000S11Q!s%'g00Z:S12g00KbS13Q10f4g00UKS14Q!s%-g00TlS15O1O1S16O1S17O1S18O1S19O3O1Q13g01[`g00O0S1:!t/%O2S1;O1S1<g01\BS1=Q1;g01\`g003>S1>p,2Σ!s}%?f5O3g01^F!sK%8OS1@!sn%f4f3O4O2O3g000hS1Af5f3O2Q1Ag001DS1B!sI$2Q1Bf6f5O2O2g018og00;MS1Cg00RoS1Dg00L<S1Eg001aQ!tM0FO2S1GQ1CQ13!v:%>ES1HQ1Fg004YS1Ig0057S1JQ!s%Cg006AS1K!t#%LO1S1M!s2%NO1!s$/S1OO1S1PO2S1QQ1EO3S1R!tQ$Ag01:]S1SQ!tg%T!s<%Q1BQ1FQ1IQ!tUI5\S1U!s7'U!sF1U!s8'!tv&VO1S1W!s2%X!tv1!s$;S1YO2S1Zg008@!vm1[O2S1\!uB+<=S1]g006fS1^Q1FO1S1_O2S1`!uO'^Q1ZO1S1aQ1Bg01=V!u\'!tm&b!s6$XO1S1cO2S1dQ1]O2S1eO2S1fQ!xR$0NS1g!st$ZQ1_!y6$Q1a!va$O2S1h!t:'eQ!tn%i!vq'[g01>3!yK$?TO2S1jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2!sv$GQ1qg00G6S1rg00HZg00<ES1sp,1kO1!wv$H!uK$0>eg00@E!vE$!sD$2O1S1tp,!t>%ug00AbQ!s`'O1S1vO2S1wp,3uspO4S1xf7f6O3f0!tF%!tO$RQ1pQ1rQ1xf;f:!sC%!s:%CQ1TQ1o!sC&?f>!sC%!s:%CQ1\Q1n!sC&CfB!sC%!s:%CQ1`Q1m!sC&GfF!sC%!s:%CQ1fQ1l!sC&KfJ!sC%!s:%CQ1hQ1k!sC&OfN!sC%!s:%CQ1iQ1j!sC&SfR!sC%iQ1jg01^hQ1;Q1?fYQ!~X+XfWO4S1yfSO5g01_I!sI$yQ1?O3g01_`!vk'mp,2HAfYfXf0O6g01a?!zP,fYfXO3!tN$DQ1EfZ!x&&3!t4$HfZQ1PO2!}8$!|w+fZf!{D$z!yC$!s=$!yr%zg01b_S1{!#4/%1dDS1|fZO2O2!sJ+!}Z4!~H$}!|H,~!z]&S!s_%!s$%!v7&!t|$f0!t{&\!t{2]!t{7]f\O2S20!t{220Q!tv&Q1|f]!tq-20Q!tR-]!tR/!t:-^!t:7^f]O2S21!t:31!t:/^!t:/1!t:/^!ud2]f\!ud%!tC'`!tC7af`O2S22!tC32!tC/a!tC/2!tC/a!uU0!sx$bfaO2S23!sx33!sx/b!sx/3!sx/b!u;0af`!u;%!t%$dfcO!tx31BfefdO2S24!t//e!t//4!t//e!u#-!sh'ffeO2S25!sh/f!sh/5!sh/f!to-efd!to%!sq'hfgO!v[0h!sn-1BfifhO2S26!sw/iO!#<H$ejfkQ19!sU$g00N8S27!s8&g01fRS28Q19fk!sx'27fl!sV%!s?%l!sN%lS29flfkQ1FQ1YO4f0Q27fm!sn'hIS2:!~>2nQ19!~|,mflO4S2;!s8+!sp'S2<f0fhg00TRS2=Q1<Q1=!#3d$Q19O3O2S2>O:i202HlpB0120f0O1!tm&mO2Q!tH3Q19fnQ2<Q2;g01ihQ27!s9$O2!}]$IQ1VO1S2?Q1sfnO1O2g00SKS2@Q10Q11!sU$sQ1Dg00T0S2AQ19Q2?Q2=!sC$?O2S2Bfn!sd&!s=&!sq'S2CO<g00MQS2D!tr&!tG$AQ!t?-S2EQ!t=,8!t=$Ag01jSS2F!t='!t2/CO<f0O4Q2EQ2DQ12!}8$0fo!v@$S2GO1!s;'!tY$oO!tw$3S2HO1S2Ig01k5S2JQ2GQ2H!tI,!sl$O1!tN$3Q11O1!s?$0g00VR!su,!s>$sf0O1O3!tH&1f0O3g00Vo!s1$2O3i211y!wf$1i221x!s1$2S2Kfo!ta+=!tn,O2S2L!ua+O<O3fjO4Q2IQ2DQ27g00NPQ!#Et%0!wi$Oo!#@C&2S2Mg00QMS2N!xC&sQ2MO1S2O!s1$N!sK%PQ!xB4Q2AQ2MQ2O!x='OO2Q2N!s\'!tq+!sj&O<p,4HlenO4S2QQ2P!wE$g!u{%p,1kQ15O3S2R!s;26O3S2S!s8/4Q15O1O3S2TO2S2U!}v&!w%&!#?g&EO3S2V!s@7bO3S2W!s=4I!#BT$3S2XO2S2YO2S2Zg00UjS2[Q2RQ2UQ2VQ2Y!xc@2K!ts%!s}'!u|'!#@l%2S2\Q15Q1E!s@'EO2O<Q2[Q2SQ2TQ2WQ2X!t0Q\Q16Q1b!sw'b!sw%!shR!vs%!u|'!sr'!v2&2O<O6O6p,2HkO4S2]Q!v8$WRS2^frO1Q1AQ1EQ1sfrO1O2Q2^!vs'!s>&!ut,_Q2^!y6%!sB'!yz+`!sA$!z:$a!sD&2OO2S2bg00X7S2cQ1FQ1PO2S2d!se'F!#7M%E!s?&e!s4'QO2S2fpB1000!s+%S2gQ2cfv!#<W%AQ1EfvO2Q!sZ,Hfx!sC$O2!s^/g01A!w#$1cO2S2h!#@0$!w/$!s_'c!|J&EQ1d!sc1S2i!sK'bO2S2jg00M5S2kg01A^!s|%f1O3pB0000i232Ha!~N$3S2lQ2jQ2k!sf'!t$/!sF$mQ2cQ1uQ1vO2S2n!sN'u!tf,v!s1,wO2S2o!ti1pg00Xhg00D`!#HO-2q!xh$!wP$rO2S2s!wU'q!sv+2r!s1'g00F<S2tQ2q!s<$S2u!uy3vg00YYS2w!sJ,x!#6d+2r!}d$O1!s6'q!#JW$;hS2yQ2rQ2!uH$H!sc,zO2O3!t''{g00ZSS2|!sF%Q2=g00[:g00[`O2S2}!w`&2rO2eO3S2~!#AD&EQ2z!x#%2z!sE$O2S30g00\FS31g00\bS32!tE+33eS34Q33Q2w!w=+35!#8},v!#3}$36!uB+1uQ1BQ2yQ1vQ2t!s\,7O2!wY$!u=+38Q2|!sF,9!ye'!x0$CQ2o!s7$w!s7$!v}'S3:g00^F!s],;!sL$!tU$!#Ay$!s4%w!wr&w!#3u$!se+<g00^m!se,=Q36!u/&37!uB$!sP'>g00_S!sP,?!sP,1wQ1u!sP,@Q31Q32!sQ,AeS3BQ3AQ2wp+0!}_&!vS-P!xl&S3!#HQ%p+01F!vU'PQ2t!s7&!}O$Q1H!s5,S3D!va,Q2|!s@'Q!xc+1PO2eS3!#G{,EQ3D!xc%3D!sz'!u$$p+01G!s}&FeQ3F!xU$!t7'GQ!tm'Q!tk1Q!ti-Q!x?/H!x?$!t]$3!y+$I!x7$f!th$Q!sZ&S3J!vN'!t8'KeS3LQ3K!#Z-$fiS3Mg00`YS3NO1g00gIS3OQ!s3&hGS3PQ11f!#BZ$iCS3QQ11!sB$iaS3Rg00jES3S!s;'k0S3Tg00kOS3UQ3Ug00koS3Vg01BnS3WQ!sQ&Q3TQ!sG$Q3Vg00lOS3X!sB:m3S3Y!t|%m^S3Z!vB$KO2S3[g0129S3\g00nhS3]Q!#C}&3^O4g00oKS3_O7O6g00okS3`Q3UO1Q3R!t97Q!tP9Q!tK$Q3^g013CS3aQ3[O4Q3_O7Q!sw+!s`C0nAS3b!s`,O8O8g014M!s^,VO2S3cg014of0f2Q2=g015aS3dg016AS3eO!{:$!s6%af0f!yq$eO!s7$7M!v5$Ef1O3O4S3fi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127!#=o&1f0Q2!#Uk$CRS3g!{p&1AQ2?f1!#52%?f!#:o1pB1127f0Q1sp+01MO1fLfMO3i287__arith!tC$8!se%!sM&LO1O2ei293H15!sF$9i2:3H14!s3$:i2;3H13!s3$;i2<3H12!s3$<i2=3H11!s3$=i2>3H10!s3$>i2?2H9!s2$?i2@2H8!s2$@i2A2H7!s2$Ai2B2H6!s2$Bi2C2H!tK%Ci2D2H!tJ%Di2E2H!tI%Ei2F2H!t-%Fi2G1H!s1$Gi2H7__sat!tJ&Hi2I!s7&!th%Ii2J!s7&!u-%Ji2K!s7&!t%%Ki2L!s7&!tF%Li2M!s7&!tc%Mi2N5cstr!sh%Ni2O!s5$!t0%Oi2P!s5$!tP%Pi2Q4cstr!s4$Qi2R3Hk!sA%Ri2S5Hlen!s5%Si2T3Hi!s3%Ti2U3Hl!s3%UO4Q2>fhO:Q29g01k^S3h!y4$1Q2<!y/$l;S3i!s9-Q!sG,;O3Q!sB,;O3O4Q!#N&'oO!#N&,!#K,$3j!#N&4Q!#M}-!#Kf+LO<f1O4Q3j!#M}/p!#M}$3k!#M}1p!#M}&3lO1S3mQ2JQ3kQ3l!#FGAfp!sd+=!sq,O2!#L}0kO4Q3mQ!#K=%]Q2ZQ2^fs!#F7-s!#F70!#E~,2`Q2aQ2bQ2dQ!#Dp$w!#Dp-w!#Dp1y!#Dp5Q2hQ2iQ2lQ2mQ2nQ2pQ2sQ2vQ2xQ2{Q2~Q30Q!#?A$35Q38Q39Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q!#<7-!#8~$Q!#;|-G!#;|2G!#;|0!#:}&n!#;|3G!#:E&!#;m,!#U<%3n!#;m3H!sn&oeQ3oQ3GQ3HQ3IQ3JQ!#:X&!s%&3MQ3NO1Q!#:O+giS3p!sA$PQ11f2O2f!s2'3O2O4Q!#:^%!#8R9g011US3q!#8nSg012`S3r!tI$!#:A$U!#LK%S3sQ!#:9$1YO2S3tO3S3uQ!#9?-S3v!#9:A!t#%[!t&'!#l1%2O3S3w!sq$s!sq+x!#:7-!u@:xQ3vO7S3yO8Q3cQ3!#8u%!s+$!#3q$6!#8X$i2V4__x2!s4$Vi2W4__x3!s4$W!wN,!#]v'2!uZ$f0!z}&Bf0f1O2f2!#^D0!w^%3!sK+3!s\%1!{>0127!s+$V!s+$Wf0Q1Fp+01Lp+01MfNO!t|%8!s}+!sC+KO2!#Nw+Z!#9R$2O2e!sV$!#8\$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#8W$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$UQ29fnfm!#_c&ei2X1X!sA$X!#_B+n20010!s#$211000!s'$i2Y1o!sQ$YQ29fjfi!sl'g01lXfifh!#64/l!#64%z!#641l!#64'{O1S3|Q2JQ3zQ3{!#64Bl!sd+=!sq,!#642gO4S3}Q3|!#672o!#67-!#8h%~!#6:Is!#3A$4!#g[$Efs!#6=1u!#6=5S41!#6@wB!tZ&!#6C0C!#6C2C!#6C0!s5%S43!#Ic,44!#6F%C!#Ie'45!#6I+4!|Y$DQ43!#Im&46!#6L+!#KM$S47eS48Q47!#6O>!s%7g00`9S49Q3Ng00aES4:g00b1S4;!sD%clS4<!sR$!$$l'9O1S4=O1S4>O1S4?O2S4@Q!sW$Q!sR&8O2!s1'5O2S4AO3S4BO3S4Cg00dUS4DO2S4EQ!tH$Q4:!se1!$&&/Q4?O1S4FO1O1S4GO1S4HO1S4IO2S4Jg00eAS4!#L`%ej!#Lh%K!#7F&4L!s{&4FO2S4MO3S4NO3Q4DO2!tL4J!tU17O2S4O!s4'6O2O3S4P!sc2E!s/4!uC44IO1S4QO2S4RQ!sg4!sU+RQ!th4!sz5!w/29!w/,!#ca%!ts$S!sn&S4T!tvK4HO2S4U!s:1GO2S4V!u&$!sx+W!sf'W!t%=T!s/4!sJY!t:>T!s8?!#>z%O3!s$]!#?^&Q!#?Y%!s+;PQ11f:O2S4Xf:g00heS4YQ11O1O4f:Q!s2,4!sX&!s8&f6!sb&9O2S4ZO4O4f2!sU-!t51!s['5!s[&!zY$[O4f3!sM8:!sM&8O2S4\!tW1O4!#A`C!#SKX!#@L$VO2S4]Q3\!#AN&EO2S4^!#@P&4_!#S_I!#AB'!$0H'!$-V$4`O1S4a!~;%b!t6$!#Bw1U!sZ'!sW&cO1S4dO1O2!sK'LO2S4eO3S4f!#Tb'Q!#V?B!s=9!uFRNO2S4gQ3\Q!v1+!tI\!t>@4]Q3b!t3,!t1'g010MS4h!sw\b!sw+!sS@bQ3a!uY-!u[{^!tb$]!#ZQ2!uVX^!u%$!uVM!tG-!uV_W!ym:O6!yoI4f!{j+g013jS4i!wu&4gO3Q4bO3!z#M!#M2T!}41JQ!||%jO2S4k!s<&4dO2S4lO3S4m!#L=/!t#Bu!wW$k!w&+Q!#`q^!yA&k!yA3!sr]!u=-!#bY^w!u\$m!tfhkQ!#cH8!#4i9!|4]e!|4Ie!|42!t`,yO8!s$7!#Qf@!#Q^$!#QV$i2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x!s\%\i2]4__x!sd%]i2^4__x8!s4$^i2_4__x9!s4$_i2`5__x10!s5$`!{8$!s%>3Q11f4!$64%!s3$9Q1Bf8f4!#Xq,!s?%5!#r;$4n!s6&;!#p/,Q1Df6!#q+,f7f;O2Q1A!sL%!#L>'!#nT$f7O!$6P'Ef<O2Q1Df<f8!sN/!t1$8!tg%!#fV+!#O_$B!sS%!#Kn$f9f>O2f=!t~/!#Tv&:f;O2!t<%!s6$7!#Tv$:!#L<$!tY$;!s0+9O2S4o!sP&8!s5%pQ1Bf=f>!sW%Af>f9!u1/=!u1%!sG+!tF';f<!ta%!s6&=!tF%;!#Li$q!#hZ1!s+Y!#V}1!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`f0Q37Q1wQ1tp+0!#O:$IQ1vp,1j!#Wi%!s'$Gf8f9f:f;f<fMf[f}p+0!#Wk$Cp,2HjO!#V`$!#X-0!s`$EO2S4r!#X11F!#X1~!#X1sQ!#UO;!#U@H40Q!#Tcs42Q44Q45Q46Q!#S/9p-0!~PC!s%$!#K'%!#Qi94Q!$EF%4sO2Q4K!sI$LQ4JO3S4t!#M['u!sm'!s/b!tT+!#Nw'MQ4SO!#Nl+v!sP4VQ4C!sE+w!sE7!#Oh->O2!sw1x!sX'!s/5!t[8B!sb-y!sP'!s/+w!s/4!sJ5!t@>!s\+!u]5!#T''!#kd$!wB-z!sR'!s/bv!tT4!tx>!uq~!uq'!t^~!t^~!t^~!t^~!t^~!t^T!sn~!snQ!#Yle!s$~!s$|!#[pC!#Z4&<Q4XO4f4!#[+,2!#[[34\O4!#[E3!sn3!#Z|$;O2O4f5!sD27!sD&<O2!sp$3!tT5Z!#[L~!t:$cO2S4{!#X6/S4|!#XyOUQ4j!#[+$}!#[+3J!sB&Q4]O3S4~!#R@L!#Ly9!tiT!#\o$50!#Zi~!#Zi&{!#Zi7!#N~X!sr%}!#N~H}!#Zd~!#Zd2{!uVIg0111S51!sB7f>O6!uIE!t:-!#ZWu|!#ZWK~!{=,!#ZR%{Q50O3Q4}!#ZR~!#ZR'4l!}d'aO2O3S52Q3a!{I-`O1S53O2S54!yEH!s|%54Q3tO3S55!yS$l!#US5!u?m!u%&!#h7$!$qZG!#gH&U!s21!s%:53O!$q<5O1S56!s?9!sK17!$,l$!vXE!u7P!u@5!s%J}!u&E!s$AS58O2!xES!~YF!st'S59!y<x5!#bUM4eQ3aQ!{Y+!uWc!st$!#et&TH!x\-bO2g01TkQ1XO1O3!xs]!zJI:O2S5;!#3_'!uL`5;!vo2!xqd!#3i,!sr^!#d{$52!tfhl!#d{~!#d{-]!zVI]!#:X1S5<!tc,!$7q<!z\F[!#;T,!s$?!#etL!#el$!#ed$!#e\$!#eT$!#eL$!#eD$!#e;$i2a5__x1!$J{$ai2b!s5$!$9J$bi2c4__p!sC%c!#Z@K!#e=,Bf:f5!#ef36!#f4-=!#ec17!#ec-8!#bi%!sL%!#ec28!sN$f@Q1D!#cf$!#e[19!#e[:!#d;%BQ2yf:f@O2f?!ts-4q!#d>+<f=O2S5=Q5!#eb%58f<!#e[,=!#dk-@!#e{'Q1Af;f@!#eS&<Q1BQ1dQ5!#f>%AQ5:!#gd%Q1EfC!s:&=Q1BfBfC!s]'C!t,%!#f2&B!sW$!sG,!tE'?!u8$A!sZ%B!uA$2!#eya!#f?y!s+$a!s+$b!s+$cf0Q2o!#fT'!#fC%!#fW1aQ1_!#fZ9Of[fefifm!#fb4!#dg$!#fb&4r!%/H,!#fS~!#fSy!u<%26!u<-!$z<$e!#fh1!$<xFq!$L4-q!$<u1s!$L4M!~q?!#W>%!$4U1=O2!s7'OQ4AO!#b|&!#Wd+!#T~=!#SJ&8Q4[!#Tl$PQ11f5O2!$1$;4Q4\!$0v-!sW$6O2f8!$0aQ!#HID!#I1%WO2S5>Q4kO3S5?!#=@s>!srJ!#CRE!#=bE?!t<K!#;SF!#PD9:O6!#;A-!#;,o!#:S@AQ1Bf5f6O2S5@f!#7{+6O2Q!#vN'3f4O2Q4p!#70-7!#70$7!#xG$!}S&5@f7!#v:$!#6?ucf0Q1A!%:w$fuO2Q1Ffvfw!#5z'[ftfufBfJflfp!#5W$!#4g$!$_=$!#47F!#41;O5i2d2A!s@%di2e2G!#~%$ei2f2G!#~C$f!%$Q$!$Ld,12!s/&!sF$Gi2g2G!$QU$g!sREh2G!#?k$h!sR+1!sR;i2G!#@1$i!sR?!$a@$j3Hin!s3$ji2k2B!$#b$ki2l2B!$#|$l!tkEm2B!zG%m!sR'1!sR<n2B!zy%n!sR+!u?<o2B!vw%o!ukEp2B!w?%p!sREq2B!w?%q!sREr2B!w?%r!sREs2B!w?%s!w?Et2H!s~%ti2u2H!s^%ui2v2Hn!s2$vi2w2Hi!s2$wi2x1!s=%xi2y1!${^$yi2z2g!s=%zi2{1b!s1${i2|1!s^%|o").
Qed.

Lemma push_fs_rep : fs_rep (fs_push Σ k g' f) m'.
Proof.
  pose proof push_cls as Hc. pose proof push_pos as Hp. pose proof push_flags_ok as (Hfl & _).
  pose proof push_bounds as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & _ & HFw & _).
  pose proof (ART_fs Σ m HA) as FS.
  destruct FS as (F1 & _ & _ & _ & FT & (dtvbeg & Hdb & TG) & (tb & te & TT) & FB).
  (* the classes other than k: untouched *)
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
  (* class k: the walker's post *)
  assert (CLSk : fs_cls_rep FSB K g' m') by (split; [exact P_hint | split; [exact P_flags | exact P_free]]).
  assert (DIMG : forall a n, a + n <= SEGTOP_A -> disjoint_from (sm_W K FSB pos usp) a n).
  { intros a n H. apply dw_gen; [lia | unfold SHB, SEGTOP_A in *; lia | lia]. }
  assert (T' : rw_cells bsegs m' tpA [C8 (Z_to_bv 64 FSB)]).
  { apply (rw_cells_transport bsegs _ m m' _ _ FT MU WM). apply DIMG. unfold tpA, SEGTOP_A. cbn. lia. }
  assert (TG' : tga_cells (l_DTV L) dtvbeg m').
  { unfold tga_cells, dtls_cells in *. destruct TG as (G1' & G2' & G3' & G4' & (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8)).
    repeat (split; [eapply (rw_cells_transport bsegs _ m m'); [eassumption | exact MU | exact WM | apply DIMG;
                      unfold g_real_tls_get_addr, g_dtv_ptr, g_dtv1, g_got_common_flags, g_intercept_tls_get_addr, g_got_verbosity,
                        g_current_verbosity, g_tls_index, g_got_dtls_off, g_tls_dtls, SEGTOP_A; cbn; lia]|]).
    apply (rw_cells_transport bsegs _ m m' _ _ D8 MU WM). cbn [cells_size csize Nat.add].
    apply (dw_grant 4%nat (l_DTV L) 4096); [lia | reflexivity | lia | lia]. }
  assert (TT' : ttls_cells (l_T L) m' tb te).
  { unfold ttls_cells in *. apply (rw_cells_transport bsegs _ m m' _ _ TT MU WM). cbn [cells_size csize Nat.add].
    apply (dw_grant 2%nat (l_T L) 4096); [lia | reflexivity | lia | lia]. }
  (* the busy frames: the new one, the old ones untouched *)
  assert (FB' : fs_busy L ((f, k) :: frames Σ) m').
  { apply Forall_cons.
    - exists pos. cbn [fst snd]. rewrite fs_size_fsz. split; [reflexivity|]. split; [exact P_wr|]. split; [exact P_sh | exact P_last].
    - apply Forall_forall. intros [f2 k2] Hin. destruct (proj1 (Forall_forall _ _) FB (f2, k2) Hin) as (q & Hq & Wq1 & Wq2 & Cq).
      destruct (busy_slot Σ m HA f2 k2 Hin) as (Hk2 & q' & Hq' & Hf2 & Hb2). cbn [fst snd] in *.
      exists q. split; [exact Hq|]. split; [exact (wr_at_wmono m m' _ _ Wq1 WM)|]. split; [exact (wr_at_wmono m m' _ _ Wq2 WM)|].
      apply (rw_cells_transport bsegs _ m m' _ _ Cq MU WM). cbn [cells_size csize Nat.add].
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
  /\ wr_at bsegs m' f (fs_size k - 8) /\ wr_at bsegs m' (shad f) (fs_size k / 8).
Proof.
  pose proof push_cls as Hc. rewrite fs_size_fsz.
  assert (Z8 : 8 <= fsz K) by (unfold fsz; destruct Hc as [E|[E|E]]; rewrite E; cbn; lia).
  split; [exact push_art|]. split; [exact push_pres|]. split; [|exact P_sh].
  destruct P_wr as (W0 & W1 & W2). split; [lia|]. split; [lia|]. intros i Hi. apply W2. lia.
Qed.

End Push.

Lemma rw_cells_app_r : forall (m : mem) a cs1 cs2, rw_cells bsegs m a (cs1 ++ cs2) -> rw_cells bsegs m (a + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m a cs1 cs2 [[Hw Hb] W]. rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb as [_ Hb2].
  apply cells_wf_app in Hw as [Hw1 Hw2]. rewrite cells_bytes_length in Hb2 by exact Hw1.
  split; [split; [exact Hw2 | exact Hb2]|].
  rewrite cells_size_app, Nat2Z.inj_add in W. destruct W as (W0 & W1 & W2).
  split; [lia|]. split; [lia|]. intros i Hi. replace (a + Z.of_nat (cells_size cs1) + i) with (a + (Z.of_nat (cells_size cs1) + i)) by lia.
  apply W2. lia.
Qed.

Lemma rw_cells_wrat : forall (m : mem) A cs n, rw_cells bsegs m A cs -> n <= Z.of_nat (cells_size cs) -> wr_at bsegs m A n.
Proof. intros m A cs n [_ (H0 & H1 & H)] Hn. split; [lia|]. split; [lia|]. intros i Hi. apply H. lia. Qed.

Lemma rw_cells_last : forall (m : mem) a n1 j1 (x : word) n2 j2 (y : word) sz, Z.of_nat n1 + 8 + Z.of_nat n2 + 8 = sz ->
  rw_cells bsegs m a [CB n1 j1; C8 x; CB n2 j2; C8 y] -> rw_cells bsegs m (a + sz - 8) [C8 y].
Proof.
  intros m a n1 j1 x n2 j2 y sz Hsz H. pose proof (rw_cells_app_r m a [CB n1 j1; C8 x; CB n2 j2] [C8 y] H) as X.
  cbn [cells_size csize] in X. replace (a + sz - 8) with (a + Z.of_nat (n1 + (8 + (n2 + 0)))) by lia. exact X.
Qed.

Lemma sm_pre : forall Σ m k lo, ART_A Σ m -> (k = 0 \/ k = 2 \/ k = 1)%nat -> rtA_sp0 Σ - STACK_WIN <= lo ->
  fs_const (l_FSB (lay Σ)) m /\ fs_hint (l_FSB (lay Σ)) (Z.of_nat k) m (fss_hint (fs_of Σ k))
  /\ fs_flags (l_FSB (lay Σ)) (Z.of_nat k) m (fss_flags (fs_of Σ k)) /\ flags_ok (Z.of_nat k) (fss_flags (fs_of Σ k))
  /\ Z.of_nat (nbusy (fss_flags (fs_of Σ k))) <= 16 /\ 0 <= fss_hint (fs_of Σ k) < 2 ^ 61
  /\ fs_free_frames (l_FSB (lay Σ)) (Z.of_nat k) m (fss_flags (fs_of Σ k)) /\ rw_cells bsegs m tpA [C8 (Z_to_bv 64 (l_FSB (lay Σ)))]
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
     /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
     /\ fs_hint (l_FSB (lay Σ)) (Z.of_nat k) m' (fss_hint (fs_of Σ k) + j + 1) /\ fs_const (l_FSB (lay Σ)) m'
     /\ fs_flags (l_FSB (lay Σ)) (Z.of_nat k) m'
          (upd (fss_flags (fs_of Σ k)) (Z.to_nat ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))) 1)
     /\ wr_at bsegs m' (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))) (fsz (Z.of_nat k))
     /\ rw_cells bsegs m' (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k)) + fsz (Z.of_nat k) - 8)
          [C8 (Z_to_bv 64 (fl_base (l_FSB (lay Σ)) (Z.of_nat k) + (fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k)))]
     /\ wr_at bsegs m' (shad (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))))
          (fsz (Z.of_nat k) / 8)
     /\ fs_free_frames (l_FSB (lay Σ)) (Z.of_nat k) m'
          (upd (fss_flags (fs_of Σ k)) (Z.to_nat ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))) 1)) ->
  exists (Σ' : rts RTA) (f : Z),
       ASTA RTA Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 f) fc m' ms
         /\ rt_after RTA Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RTA Σ) (rt_frames RTA Σ) (bv_unsigned sp) m m'
         /\ wr_at bsegs m' f (fs_size k - 8) /\ wr_at bsegs m' (shad f) (fs_size k / 8)) c1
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
  assert (W1 : evt bsegs (sm2_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay Σ)) (fss_hint (fs_of Σ 2))
                            (fss_flags (fs_of Σ 2)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x604d18) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 2) m)).
  { unfold entry_st.
    exact (stack_malloc_2_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay Σ)) (fss_hint (fs_of Σ 2)) (fss_flags (fs_of Σ 2)) (l_DTV (lay Σ)) dtvbeg (l_TCX (lay Σ)) (l_T (lay Σ)) lo tb te
      FC FH FL OK ltac:(lia) HH FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ cf (ast_evt bsegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (sm_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm2_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : (jn < 4096)%nat /\ nth (Z.to_nat ((fss_hint (fs_of Σ 2) + Z.of_nat jn) mod 4096)) (fss_flags (fs_of Σ 2)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish Σ PMc ra sp gp (Z_to_bv 64 0x604d18) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 2%nat (Z.of_nat jn) lo _ c1 ART0 ltac:(lia)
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
  assert (W1 : evt bsegs (sm1_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay Σ)) (fss_hint (fs_of Σ 1))
                            (fss_flags (fs_of Σ 1)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x604d18) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 1) m)).
  { unfold entry_st.
    exact (stack_malloc_1_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay Σ)) (fss_hint (fs_of Σ 1)) (fss_flags (fs_of Σ 1)) (l_DTV (lay Σ)) dtvbeg (l_TCX (lay Σ)) (l_T (lay Σ)) lo tb te
      FC FH FL OK ltac:(lia) HH FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ cf (ast_evt bsegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (sm_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm1_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : (jn < Z.to_nat 8192)%nat /\ nth (Z.to_nat ((fss_hint (fs_of Σ 1) + Z.of_nat jn) mod 8192)) (fss_flags (fs_of Σ 1)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish Σ PMc ra sp gp (Z_to_bv 64 0x604d18) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 1%nat (Z.of_nat jn) lo _ c1 ART0 ltac:(lia)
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
  assert (W1 : evt bsegs (sm0_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_FSB (lay Σ)) (fss_hint (fs_of Σ 0))
                            (fss_flags (fs_of Σ 0)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x604d18) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    F fc (e_stack_malloc 0) m)).
  { unfold entry_st.
    exact (stack_malloc_0_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      (l_FSB (lay Σ)) (fss_hint (fs_of Σ 0)) (fss_flags (fs_of Σ 0)) (l_DTV (lay Σ)) dtvbeg (l_TCX (lay Σ)) (l_T (lay Σ)) lo tb te
      FC FH FL OK ltac:(lia) HH FF TLS TGA TC TT M2S FSOK HLO FSL HD HDL Hdb HX HXL HT HTL ST
      ltac:(unfold RT_STACK in *; lia) ltac:(unfold USTACK_TOP in *; lia) MI0). }
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ cf (ast_evt bsegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (sm_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. apply Hkont. unfold sm0_post in Hc1.
  apply AST_exI in Hc1 as (jn & Hc2).
  assert (PURE : Z.of_nat jn < 16384 /\ nth (Z.to_nat ((fss_hint (fs_of Σ 0) + Z.of_nat jn) mod 16384)) (fss_flags (fs_of Σ 0)) 1 = 0).
  { destruct Hc2 as (_ & HP & _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hj & Hfree & _).
    split; assumption. }
  destruct PURE as (Hj & Hfree).
  apply (sm_finish Σ PMc ra sp gp (Z_to_bv 64 0x604d18) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m 0%nat (Z.of_nat jn) lo _ c1 ART0 ltac:(lia)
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
