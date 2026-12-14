(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface CeilWin.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require MallocFacts_inv2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd Layout Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzEnv () := KReplay.lz_vm "##`_I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit6GzInst5GzEnv;WithCeiling3gcl00I9!t&e4GzSt3GSt00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list!sF?prod00C!vZk4gptrI!v6=Z!t:b4Spec4Prog4bptrC!yfx4genvC46Stdlib5Lists4List2InK!vhA1!w025Logic2ex!unb3Lib4Step8rw_cells!sud5Image5psegs!xnl5gaddrK!zMA2I!u2dCells4cell00K!sto5C5!xf&6ZArith6BinInt1Z6to_nat!uRB1!yN76in_map!w+aMalloc<!s,%Blocks5block!{ky6o!t'~7!t'%s!t+y>g_owned_region!}I83and!}Jf3Mem5wr_at!yN<2le!xgt8blk_addr!tD<3add!tEysize!#;@=Z!#5Z;q00!|k=modulo!s~@2!s~9or!#<x>!#<5+1!vJ=pow!x,>tC!yW8notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!z:h2waK!#>\B2K!{g<!#4\+9micromega9SatDivModCZ_mod_nonneg!s,&!vF<>pow_pos!sN&!wr84True!xt>:pow!sf&K!yZ;1!#@Z;:comparison!t2>7!sL%eI!up5:ZM!s1';!s\%!w]$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!xO<3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@1I!sD?!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#G3<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!yC=!ur%1!vY<8B!u#&C!yf@CZ!sT$Checker_sou!w6?bool!#7c-!sF81!t@A=!t@0C!y~<4find!v@E!vcF7!sIE4!wxI!#:1=sub!#9m76eq_!u?9!zB35!tRI5!#9~_7!#>]$P:R!s/%RepBrwr_at_bytes_exis!#AR<7div_mod!u~=mul!sC=div!sC<=mod_pos_boundK!#9'F!#;o8!#:S$1!#=Ec9LiaTuning9zify_done!x5F6I!#8-?0C!#>=;length!#?Mg8!x;%!#Ll3!#R=+!v>e3ArrA!#R<&_of_u8ar!#F_<6of_na!#Bz88!|3%_!sd44Znat5Z2Nat2id!#335;ZifyClasses7rew_iff!z[>ax!sjB5mkrel!ts87iff_sym!tr9Nat2Z7inj!tP$!t3Dapp!sK68ZifyInst@!vK%_!#Qy$_eq!tC>9is!#CrB8max_spec".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* ------------------------------------------------------------------------- *)
(* Definitions                                                               *)
(* ------------------------------------------------------------------------- *)

(** The caller's resources: its blocks, and the bound below which its frame lies (the auxiliary vector's). *)
Record gcl := mkGCl { cl_LB : list block; cl_B : Z }.

Definition oblock (o : gptr * Z) : block := (fst (fst o), snd (fst o), snd o).
Definition oblocks (O : list (gptr * Z)) : list block := map oblock O.

Definition genv (c : gcl) (s : GSt) (m : mem) (O : list (gptr * Z)) (sp tp : word) (lo : Z) : Prop :=
  RHEAP (gs_p s) (oblocks O ++ cl_LB c) m
  /\ relro_clean m
  /\ rauxv_ok m (cl_B c) /\ bv_unsigned sp <= cl_B c /\ cl_B c < 2 ^ 62
  /\ stk psegs m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp /\ alloc_ceiling <= lo /\ GLOBALS_TOP <= lo
  /\ (exists errv : word, rw_cells psegs m (errno_addr tp) [C4 errv]) /\ tp = wz RATP
  /\ mem_inv psegs m /\ gfd_ok s
  (* G4 (ii): the plain inflate walk's SP47 *)
  /\ bv_unsigned sp <= 2 ^ 47.

(** The statics a caller owns: the image's writable window but mallocng's and libc's cells, errno, the stack
    guard and its GOT slot, and RELRO; [A, A + n) as an interval of them. *)
Definition gstatic (A n : Z) : Prop :=
  0x2d000 <= A /\ A + n <= 0x60000 /\ (A + n <= RELRO_LO \/ RELRO_HI <= A)
  /\ (A + n <= RMallocRep.RLIBC \/ RCTX + 928 <= A) /\ (A + n <= RERRNO \/ RERRNO + 4 <= A)
  /\ (A + n <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) /\ (A + n <= RGOT_SSP \/ RGOT_SSP + 8 <= A).

Definition gclient (c : gcl) (s : GSt) (sp : word) (A n : Z) : Prop :=
  (bv_unsigned sp <= A /\ A + n <= cl_B c)
  \/ (exists b, In b (cl_LB c) /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b)
  \/ gstatic A n.

(** The bytes a call keeps for its caller. *)
Definition gkept (c : gcl) (sp a : Z) : Prop := sp <= a \/ in_block (cl_LB c) a \/ gstatic a 1.

Definition gframe (c : gcl) (s s' : GSt) (m m' : mem) (sp : word) (X : list (Z * Z)) : Prop :=
  (forall a, 0 <= a < 2 ^ 64 -> gkept c (bv_unsigned sp) a -> outside X a ->
     m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
  /\ ps_so (gs_p s') = ps_so (gs_p s) /\ ps_fa (gs_p s') = ps_fa (gs_p s)
  /\ ghost_keep s s'.

(* ------------------------------------------------------------------------- *)
(* Facts about the definitions                                               *)
(* ------------------------------------------------------------------------- *)

Lemma fp_of_oblocks : forall O iv, In iv (fp_of gaddr O) ->
  exists b, In b (oblocks O) /\ iv = (blk_addr b, blk_addr b + blk_size b).
Proof.
  intros O iv H. unfold fp_of, oblocks in *. apply in_map_iff in H as ([[bp A] n] & <- & HIn).
  exists (oblock ((bp, A), n)). split; [apply in_map; exact HIn| reflexivity].
Qed.

Lemma genv_RHEAP : forall c s m O sp tp lo, genv c s m O sp tp lo -> RHEAP (gs_p s) (oblocks O ++ cl_LB c) m.
Proof. intros c s m O sp tp lo H. exact (proj1 H). Qed.

(** Every block the heap holds (the gz layer's and the caller's) lies below the stack and outside the image. *)
Lemma genv_block : forall c s m O sp tp lo b, genv c s m O sp tp lo -> In b (oblocks O ++ cl_LB c) ->
  0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= lo
  /\ (blk_addr b + blk_size b <= 0x10000 \/ 0x60000 <= blk_addr b).
Proof.
  intros c s m O sp tp lo b (HP & _ & _ & _ & _ & _ & _ & LOC & _) Hb.
  destruct (RHEAP_block_range_proof _ _ _ _ HP Hb) as (H1 & _ & H3 & H4 & H5). lia.
Qed.

Lemma genv_owned_below : forall c s m O sp tp lo, genv c s m O sp tp lo ->
  Forall (fun iv => snd iv <= lo) (fp_of gaddr O).
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [snd].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & H & _). exact H.
Qed.

(** A kept byte below [sp] lies below [lo]. *)
Lemma gkept_below : forall c s m O sp tp lo a, genv c s m O sp tp lo -> gkept c (bv_unsigned sp) a ->
  a < bv_unsigned sp -> a < lo.
Proof.
  intros c s m O sp tp lo a E [H|[(b & Hb & Ha)|H]] Hlt; [lia| |].
  - destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & H & _). lia.
  - destruct E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

(** What [outside] says, pointwise. *)
Lemma outside_nil : forall a, outside [] a.
Proof. intros a. exact I. Qed.

Lemma outside_one : forall lo hi a, outside [(lo, hi)] a <-> ~ (lo <= a < hi).
Proof. intros lo hi a. cbn. tauto. Qed.

(* ------------------------------------------------------------------------- *)
(* Frame laws                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma g_frame_refl : law_frame_refl gframe.
Proof.
  intros c s m sp X. split; [intros a _ _ _; split; [reflexivity| exact (fun H => H)]|].
  split; [reflexivity|]. split; [reflexivity| apply ghost_keep_refl].
Qed.

Lemma g_frame_trans : law_frame_trans gframe.
Proof.
  intros c s1 s2 s3 m1 m2 m3 sp X (F1 & S1 & A1 & G1) (F2 & S2 & A2 & G2).
  split; [| split; [congruence| split; [congruence| eapply ghost_keep_trans; eassumption]]].
  intros a Ha Hk Ho. destruct (F1 a Ha Hk Ho) as [E1 W1]. destruct (F2 a Ha Hk Ho) as [E2 W2].
  split; [congruence| auto].
Qed.

Lemma g_frame_mono : law_frame_mono gframe.
Proof.
  intros c s s' m m' sp sp' X X' (F & S & A & G) Hsp HX.
  split; [| exact (conj S (conj A G))].
  intros a Ha Hk Ho. apply F; [exact Ha| | apply HX; exact Ho].
  destruct Hk as [H|H]; [left; lia| right; exact H].
Qed.

Lemma g_frame_above : law_frame_above gframe.
Proof.
  intros c s s' m m' sp X x (F & _) Hsp Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned x) ltac:(lia) ltac:(left; exact Hsp) Ho) as [E _].
  rewrite wa_unsigned_id in E. exact E.
Qed.

(** [law_frame_local] for writes above the caller's blocks and statics (the corrected form). *)
Lemma g_frame_local_env : forall c s m m' sp X lo', munch [(lo', bv_unsigned sp)] m m' -> wmono psegs m m' ->
  (exists O tp lo, genv c s m O sp tp lo /\ lo <= lo') -> gframe c s s m m' sp X.
Proof.
  intros c s m m' sp X lo' MU WM (O & tp & lo & E & Hlo).
  split; [| split; [reflexivity| split; [reflexivity| apply ghost_keep_refl]]].
  intros a Ha Hk Ho. split.
  - apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    intros [H1 H2]. pose proof (gkept_below c s m O sp tp lo a E Hk H2). lia.
  - apply WM.
Qed.

Lemma g_rd_frame : law_rd_frame gframe rd_eof.
Proof. intros c s s' m m' sp X fd (_ & _ & _ & G & _) H. exact (G fd H). Qed.

Lemma g_wr_frame : law_wr_frame gframe wr_ok.
Proof. intros c s s' m m' sp X fd (_ & _ & _ & _ & G) H. exact (G fd H). Qed.

(* ------------------------------------------------------------------------- *)
(* Client laws                                                               *)
(* ------------------------------------------------------------------------- *)

Lemma g_client_frame : law_client_frame gframe gclient.
Proof. intros c s s' m m' sp X E n _ H. exact H. Qed.

Lemma gclient_kept : forall c s sp E n x, gclient c s sp E n -> E <= x < E + n -> gkept c (bv_unsigned sp) x.
Proof.
  intros c s sp E n x [[H1 H2]|[(b & Hb & H1 & H2)|H]] Hx.
  - left. lia.
  - right; left. exists b. split; [exact Hb| lia].
  - right; right. unfold gstatic in *. lia.
Qed.

Lemma g_client_keep : law_client_keep gframe gclient.
Proof.
  intros c s s' m m' sp X E n x (F & _) Hc Hx Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned x) ltac:(lia) (gclient_kept c s sp E n _ Hc Hx) Ho) as [Ex _].
  rewrite wa_unsigned_id in Ex. exact Ex.
Qed.

Lemma g_client_stack : law_client_stack genv gclient.
Proof.
  intros c s m O sp tp lo E n Henv [[H1 H2]|[(b & Hb & H1 & H2)|H]].
  - right. exact H1.
  - left. destruct (genv_block c s m O sp tp lo b Henv ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & H & _).
    lia.
  - left. destruct Henv as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

Lemma g_client_laws : client_laws genv gframe gclient.
Proof. split; [exact g_client_frame| split; [exact g_client_keep| exact g_client_stack]]. Qed.

Lemma g_client_sp : law_client_sp gclient.
Proof.
  intros c s sp sp' E n H Hsp.
  destruct H as [[H1 H2]|H]; [left; split; lia| right; exact H].
Qed.

(** HarnessPro's [L_cmono], [L_csub], [L_cframe], [L_fclient]. *)
Lemma g_cmono : forall c s sp sp' a n, gclient c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> gclient c s sp' a n.
Proof. intros. eapply g_client_sp; eassumption. Qed.

Lemma g_csub : forall c s sp a n a' n',
  gclient c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> gclient c s sp a' n'.
Proof.
  intros c s sp a n a' n' H H1 H2 H3.
  destruct H as [[K1 K2]|[(b & Hb & K1 & K2)|K]].
  - left. lia.
  - right; left. exists b. split; [exact Hb| lia].
  - right; right. unfold gstatic in *. lia.
Qed.

Lemma g_cframe : forall c s m O sp sp' tp lo a n,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  gclient c s sp' a n.
Proof.
  intros c s m O sp sp' tp lo a n (_ & _ & _ & SPB & _) H1 H2 H3. left. lia.
Qed.

Lemma g_fclient : forall c s s' m m' sp X a n,
  gframe c s s' m m' sp X -> gclient c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ gclient c s' sp a n.
Proof.
  intros c s s' m m' sp X a n Hf Hc Ho. split; [| exact Hc].
  intros x Hx. exact (g_client_keep c s s' m m' sp X a n x Hf Hc Hx (Ho _ Hx)).
Qed.

(** [L_fdrop], corrected: a written interval of the caller's stack between [lo] and [sp] is no client byte. *)
Lemma g_fdrop_env : forall c s s' m m' sp X,
  gframe c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, genv c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  gframe c s s' m m' sp [].
Proof.
  intros c s s' m m' sp X (F & R) (s0 & m0 & O & sp0 & tp & lo & E & HX).
  split; [| exact R]. intros a Ha Hk _. apply F; [exact Ha| exact Hk|].
  assert (Ha' : bv_unsigned sp <= a \/ a < lo).
  { destruct Hk as [Hk|[(b & Hb & Hab)|Hs]]; [left; exact Hk| right| right].
    - destruct (genv_block c s0 m0 O sp0 tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & _). lia.
    - destruct E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold gstatic, GLOBALS_TOP in *. lia. }
  clear - HX Ha'. induction X as [|[l h] X IH]; [exact I|].
  inversion HX as [|? ? Hlh HX']; subst. cbn [fst snd] in Hlh. cbn. split; [lia| apply IH; exact HX'].
Qed.

(* ------------------------------------------------------------------------- *)
(* Memory facts                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma psegs_w_r : forallb (fun seg => negb (seg_writable seg) || seg_readable seg) psegs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma find_segment_in_g : forall segs a n seg, find_segment segs a n = Some seg -> In seg segs.
Proof.
  induction segs as [|s0 segs IH]; intros a n seg H; cbn in H; [discriminate|].
  destruct (_ && _); [injection H as <-; left; reflexivity| right; eapply IH; eassumption].
Qed.

Lemma wview_mrd_g : forall (m : mem) a, wview psegs m a <> None -> exists b, mrd psegs m a = Some b.
Proof.
  intros m a H. unfold wview, mrd in *. destruct (m a) as [b|]; [exists b; reflexivity|].
  unfold seg_rom, memory_read.
  destruct (find_segment psegs (bv_unsigned a) 1) as [seg|] eqn:FS; [| contradiction].
  change (Z.of_N 1) with 1. rewrite FS.
  pose proof (find_segment_in_g _ _ _ _ FS) as IN.
  pose proof psegs_w_r as W. rewrite forallb_forall in W. specialize (W seg IN).
  destruct (seg_writable seg) eqn:SW; [| contradiction]. cbn in W. rewrite W.
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at _ _) as [b|]; [| contradiction]. exists b. reflexivity.
Qed.

Lemma stk_wmono_g : forall (m m' : mem) lo hi, stk psegs m lo hi -> wmono psegs m m' -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [Hw _]. pose proof (W _ Hw) as Hw'. split; [exact Hw'| exact (wview_mrd_g m' _ Hw')].
Qed.

Lemma outside_of_forall : forall W a, (forall iv, In iv W -> ~ (fst iv <= a < snd iv)) -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; [exact I|]. cbn. split.
  - exact (H (l, h) (or_introl eq_refl)).
  - apply IH. intros iv Hiv. apply H. right. exact Hiv.
Qed.

(** The gz layer's blocks and the caller's are apart. *)
Lemma genv_sep : forall c s m O sp tp lo b1 b2, genv c s m O sp tp lo -> In b1 (oblocks O) -> In b2 (cl_LB c) ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
Proof.
  intros c s m O sp tp lo b1 b2 E H1 H2. pose proof (genv_RHEAP _ _ _ _ _ _ _ E) as HP.
  apply (RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; left; exact H1| apply in_or_app; right; exact H2|].
  pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
  intros Eq. revert ND. apply (in_map blk_id) in H1, H2. rewrite Eq in H1. clear - H1 H2.
  induction (map blk_id (oblocks O)) as [|x l IH]; [contradiction|]. cbn [app]. intros ND.
  inversion ND as [|? ? NI ND']; subst.
  destruct H1 as [->|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH H1 ND')].
Qed.

(** What [genv] reads besides the heap and the stack: the auxiliary vector at or above [cl_B c], its cell, RELRO,
    errno. *)
Definition genv_cell (c : gcl) (a : Z) : Prop :=
  cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI \/ RERRNO <= a < RERRNO + 4.

Lemma genv_munch : forall c s m m' O sp sp' tp lo W,
  genv c s m O sp tp lo -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (rclient_write_ok (oblocks O ++ cl_LB c)) W ->
  (forall a, genv_cell c a -> outside W a) ->
  stk psegs m' lo (bv_unsigned sp') -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= bv_unsigned sp ->
  genv c s m' O sp' tp lo.
Proof.
  intros c s m m' O sp sp' tp lo W
    (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & GFD & SPW)
    MU WM MI' WOK OUT ST' LOSP' SPS'.
  assert (SPB' : bv_unsigned sp' <= cl_B c) by lia.
  assert (AG : forall A n, (forall a, A <= a < A + n -> genv_cell c a) -> agree_on m m' A n).
  { intros A n H x Hx. apply MU. apply OUT. apply H. exact Hx. }
  split; [eapply RHEAP_frame_proof; eassumption|].
  split. { intros a Ha. rewrite (MU a); [apply RC; exact Ha|]. apply OUT. right; right; left. exact Ha. }
  split.
  { destruct AUX as (av & vs & r & rnd & C & BA & BR & R).
    exists av, vs, r, rnd.
    split; [eapply rw_cells_agree; [exact C| apply AG; intros a Ha; cbn in Ha; right; left; lia]|].
    split; [eapply bytes_at_agree; [exact BA| apply AG; intros a Ha; left; lia]|].
    split; [eapply bytes_at_agree; [exact BR| apply AG; intros a Ha; left; lia]| exact R]. }
  split; [exact SPB'|]. split; [exact B62|]. split; [exact ST'|]. split; [exact LOSP'|]. split; [exact LOC|].
  split; [exact LOG|].
  split.
  { exists errv. eapply rw_cells_agree; [exact ERR|]. apply AG. intros a Ha. cbn in Ha. rewrite TP in Ha.
    rewrite unsigned_lit in Ha by (unfold RATP; lia). right; right; right. unfold RATP, RERRNO in *. lia. }
  split; [exact TP| split; [exact MI'| split; [exact GFD| lia]]].
Qed.

(** The gz layer's writes: inside its allocations or the free stack. *)
Lemma genv_own : forall c s m m' O sp sp' tp lo,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp' <= bv_unsigned sp ->
  munch ((lo, bv_unsigned sp) :: fp_of gaddr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  genv c s m' O sp' tp lo.
Proof.
  intros c s m m' O sp sp' tp lo E Hsp MU WM MI'.
  pose proof E as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & _ & TP & MI & _).
  eapply genv_munch; [exact E| exact MU| exact WM| exact MI'| | | | lia| lia].
  - constructor; [left; cbn [fst]; exact LOC|].
    apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). right; right.
    exists b. split; [apply in_or_app; left; exact Hb| cbn [fst snd]; lia].
  - intros a Ha. cbn [outside]. split.
    + unfold genv_cell, RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. lia.
    + apply outside_of_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
      destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
      unfold genv_cell, RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. lia.
  - destruct (stk_split psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
    exact (stk_wmono_g _ _ _ _ ST1 WM).
Qed.

(** A kept byte of the caller is outside the gz layer's writes. *)
Lemma gkept_own : forall c s m O sp tp lo a, genv c s m O sp tp lo -> 0 <= a < 2 ^ 64 ->
  gkept c (bv_unsigned sp) a -> outside ((lo, bv_unsigned sp) :: fp_of gaddr O) a.
Proof.
  intros c s m O sp tp lo a E Ha Hk. cbn [outside]. split.
  - intros [H1 H2]. pose proof (gkept_below c s m O sp tp lo a E Hk H2). lia.
  - apply outside_of_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b1 & Hb1 & ->). cbn [fst snd].
    destruct (genv_block c s m O sp tp lo b1 E ltac:(apply in_or_app; left; exact Hb1)) as (_ & _ & K1 & K2).
    pose proof E as (_ & _ & _ & _ & _ & _ & LOSP & _ & LOG & _).
    destruct Hk as [Hk|[(b2 & Hb2 & Hab)|Hs]].
    + lia.
    + destruct (genv_sep c s m O sp tp lo b1 b2 E Hb1 Hb2); lia.
    + unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Env laws                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma g_mem_inv : law_mem_inv psegs genv.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _). exact MI. Qed.

(** The ghost's fd facts, as the harness takes them (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessCaseR.v / [L_rd_env], [L_wr_env] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessEpi.v). *)
Lemma g_rd_env : forall c s m O sp tp lo fd, genv c s m O sp tp lo -> rd_eof s fd.
Proof. intros c s m O sp tp lo fd (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _). exact (R fd). Qed.

Lemma g_wr_env : forall c s m O sp tp lo fd, genv c s m O sp tp lo -> wr_ok s fd.
Proof. intros c s m O sp tp lo fd (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & W) & _). exact (W fd). Qed.

(** G4 (ii): the env's sp is at most 2^47 (the plain inflate walk's SP47). *)
Lemma g_sp47 : forall c s m O sp tp lo, genv c s m O sp tp lo -> bv_unsigned sp <= 2 ^ 47.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SPW). exact SPW. Qed.

Lemma g_stk : law_stk psegs genv.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & ST & _). exact ST. Qed.

Lemma g_heap_below : law_heap_below gaddr genv.
Proof. intros c s m O sp tp lo E. exact (genv_owned_below c s m O sp tp lo E). Qed.

Lemma g_stack_sep : law_stack_sep gaddr genv.
Proof.
  intros c s m O sp tp lo E. eapply Forall_impl; [| exact (genv_owned_below c s m O sp tp lo E)].
  intros iv H. left. exact H.
Qed.

Lemma g_perm : law_perm genv.
Proof.
  intros c s m O O' sp tp lo P (HP & REST). split; [| exact REST].
  eapply RHEAP_perm; [exact HP|]. apply Permutation_app_tail. apply Permutation_map. exact P.
Qed.

Lemma g_own_write : law_own_write psegs gaddr genv gframe.
Proof.
  intros c s m m' O sp tp lo E MU WM MI'. pose proof E as (_ & _ & _ & _ & _ & _ & LOSP & _).
  split; [eapply genv_own; [exact E| lia| exact MU| exact WM| exact MI']|].
  split; [| split; [reflexivity| split; [reflexivity| apply ghost_keep_refl]]].
  intros a Ha Hk _. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. exact (gkept_own c s m O sp tp lo a E Ha Hk).
Qed.

Lemma g_push : law_push psegs gaddr genv.
Proof. intros c s m m' O sp sp' tp lo E Hsp MU WM MI'. exact (genv_own c s m m' O sp sp' tp lo E Hsp MU WM MI'). Qed.

Lemma g_pop : law_pop psegs genv.
Proof.
  intros c s m O sp sp' tp lo s0 m0 O0 (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & ERR & TP & MI & GFD & _)
    (_ & _ & _ & SPB0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & SPW0) Hsp STK.
  split; [exact HP|]. split; [exact RC|]. split; [exact AUX|]. split; [exact SPB0|]. split; [exact B62|].
  split; [exact (stk_merge psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST STK ltac:(lia))|].
  split; [lia|]. split; [exact LOC|]. split; [exact LOG|]. split; [exact ERR|]. split; [exact TP|].
  split; [exact MI|]. split; [exact GFD| exact SPW0].
Qed.

Lemma g_client_sep : law_client_sep gaddr genv gclient.
Proof.
  intros c s m O sp tp lo E n Henv Hc. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b1 & Hb1 & ->). cbn [fst snd].
  destruct (genv_block c s m O sp tp lo b1 Henv ltac:(apply in_or_app; left; exact Hb1)) as (_ & _ & K1 & K2).
  pose proof Henv as (_ & _ & _ & _ & _ & _ & LOSP & _ & LOG & _).
  destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|Hs]].
  - right. lia.
  - destruct (genv_sep c s m O sp tp lo b1 b2 Henv Hb1 Hb2); [right| left]; lia.
  - unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

Lemma g_client_write : law_client_write psegs genv gframe gclient.
Proof.
  intros c s m m' O sp tp lo E n Henv Hc MU WM MI'.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & _ & TP & MI & _).
  split.
  - eapply genv_munch; [exact Henv| exact MU| exact WM| exact MI'| | | exact (stk_wmono_g _ _ _ _ ST WM)| lia| lia].
    + constructor; [| constructor]. unfold rclient_write_ok. cbn [fst snd].
      destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|Hs]].
      * left. lia.
      * right; right. exists b2. split; [apply in_or_app; right; exact Hb2| lia].
      * right; left. unfold gstatic, RMallocRep.RGOT_SSP, RMallocRep.RLIBC in *. lia.
    + intros a Ha. cbn [outside]. split; [| exact I].
      destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|Hs]].
      * unfold genv_cell, RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. lia.
      * destruct (genv_block c s m O sp tp lo b2 Henv ltac:(apply in_or_app; right; exact Hb2)) as (_ & _ & K1 & K2).
        unfold genv_cell, RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. lia.
      * unfold genv_cell, gstatic, RAUXV_CELL, RMallocRep.RLIBC, RCTX, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *.
        lia.
  - split; [| split; [reflexivity| split; [reflexivity| apply ghost_keep_refl]]].
    intros a Ha Hk Ho. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. exact Ho.
Qed.

Lemma g_relro : law_relro genv RELRO_LO RELRO_HI.
Proof. intros c s m O sp tp lo (_ & RC & _). exact RC. Qed.

Lemma g_sp_bound : law_sp_bound genv.
Proof. intros c s m O sp tp lo (_ & _ & _ & SPB & B62 & _). lia. Qed.

(** [GzEnvLaws.env_laws], all of it ([LAWS] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessTop.v). *)
Lemma g_env_laws : env_laws psegs gaddr genv gframe gclient.
Proof.
  exact (conj g_mem_inv (conj g_stk (conj g_stack_sep (conj g_perm (conj g_own_write (conj g_push (conj g_pop
           (conj g_frame_local_env (conj g_frame_refl (conj g_frame_trans (conj g_frame_mono (conj g_frame_above
           (conj g_client_sep g_client_write))))))))))))).
Qed.

(* ------------------------------------------------------------------------- *)
(* After a callee                                                            *)
(* ------------------------------------------------------------------------- *)

(** [genv_munch] where the callee also sets errno. *)
Lemma genv_munch_e : forall c s s' m m' O sp sp' tp lo W,
  genv c s m O sp tp lo -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (rclient_write_ok (oblocks O ++ cl_LB c)) W ->
  (forall a, (cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI) -> outside W a) ->
  stk psegs m' lo (bv_unsigned sp') -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= bv_unsigned sp ->
  (exists e : word, rw_cells psegs m' (errno_addr tp) [C4 e]) -> gs_p s' = gs_p s -> ghost_keep s s' ->
  genv c s' m' O sp' tp lo.
Proof.
  intros c s s' m m' O sp sp' tp lo W (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & _ & TP & MI & GFD & SPW)
    MU WM MI' WOK OUT ST' LOSP' SPS' ERR' Ep G.
  assert (SPB' : bv_unsigned sp' <= cl_B c) by lia.
  assert (AG : forall A n, (forall a, A <= a < A + n ->
                 cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI) -> agree_on m m' A n).
  { intros A n H x Hx. apply MU. apply OUT. apply H. exact Hx. }
  split; [rewrite Ep; eapply RHEAP_frame_proof; eassumption|].
  split. { intros a Ha. rewrite (MU a); [apply RC; exact Ha|]. apply OUT. right; right. exact Ha. }
  split.
  { destruct AUX as (av & vs & r & rnd & C & BA & BR & R).
    exists av, vs, r, rnd.
    split; [eapply rw_cells_agree; [exact C| apply AG; intros a Ha; cbn in Ha; right; left; lia]|].
    split; [eapply bytes_at_agree; [exact BA| apply AG; intros a Ha; left; lia]|].
    split; [eapply bytes_at_agree; [exact BR| apply AG; intros a Ha; left; lia]| exact R]. }
  split; [exact SPB'|]. split; [exact B62|]. split; [exact ST'|]. split; [exact LOSP'|]. split; [exact LOC|].
  split; [exact LOG|]. split; [exact ERR'|]. split; [exact TP|]. split; [exact MI'|].
  split; [exact (gfd_ok_keep s s' G GFD)| lia].
Qed.

(** A callee that writes only its frame [sp - k, sp) and errno, and changes no allocator state: [genv] again
    and its caller's frame (musl's syscall wrappers; their contracts' last step). *)
Lemma genv_sys : forall c s s' m m' O sp tp lo k,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - k -> 0 <= k ->
  munch [(bv_unsigned sp - k, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)] m m' ->
  wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
  (exists e : word, rw_cells psegs m' (errno_addr tp) [C4 e]) ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  genv c s' m' O sp tp lo /\ gframe c s s' m m' sp [].
Proof.
  intros c s s' m m' O sp tp lo k E Hk Hk0 MU WM MI' ST' ERR' Ep G.
  pose proof E as (_ & _ & _ & SPB & _ & _ & LOSP & LOC & LOG & _ & TP & _).
  assert (TPv : bv_unsigned tp + -164 = RERRNO) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  split.
  - eapply genv_munch_e; [exact E| exact MU| exact WM| exact MI'| | | exact ST'| lia| lia| exact ERR'| exact Ep| exact G].
    + constructor; [left; cbn [fst]; lia|]. constructor; [| constructor]. right; left. cbn [fst snd]. rewrite TPv.
      unfold RERRNO, RMallocRep.RLIBC, RCTX, RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
    + intros a Ha. cbn [outside]. rewrite TPv.
      unfold RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. repeat split; lia.
  - split; [| split; [rewrite Ep; reflexivity| split; [rewrite Ep; reflexivity| exact G]]].
    intros a Ha Hk' _. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. cbn [outside]. rewrite TPv.
    split; [| split; [| exact I]].
    + intros [H1 H2]. pose proof (gkept_below c s m O sp tp lo a E Hk' H2). lia.
    + intros [H1 H2]. destruct Hk' as [Hk'|[(b & Hb & Hab)|Hs]].
      * unfold RERRNO, GLOBALS_TOP in *. lia.
      * destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & K2).
        unfold RERRNO, GLOBALS_TOP in *. lia.
      * unfold gstatic in Hs. lia.
Qed.

(** two facts: the free stack lies above the image ([law_lo_img]), and no owned block starts at
    0. *)
Lemma g_lo_img : law_lo_img genv 0x60000.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold GLOBALS_TOP in LOG. exact LOG. Qed.

Lemma g_owned_pos : forall c s m O sp tp lo, genv c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of gaddr O).
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (H & _). exact H.
Qed.

(** [law_owned_align]: every owned block is mallocng's, 16-aligned ([rblock_range]). *)
Lemma g_owned_align : law_owned_align gaddr genv.
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst].
  destruct (RHEAP_block_range_proof _ _ _ _ (genv_RHEAP _ _ _ _ _ _ _ E) ltac:(apply in_or_app; left; exact Hb))
    as (_ & H & _). exact H.
Qed.

(** [law_heap_img]: a block lies below the image or above it ([rblock_range]). *)
Lemma g_heap_img : law_heap_img gaddr genv 0x10000 0x60000.
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & _ & K). exact K.
Qed.

(** An owned block lies in its group's region ([rblock_inside]), which starts and ends on a page, ends at or below
    the stack's low bound (alloc_ceiling <= lo), and which mallocng's representation keeps mapped ([rshadow_rep]'s
    [wr_at]). *)
Lemma g_owned_region : forall c s m O sp tp lo b, genv c s m O sp tp lo -> In b (oblocks O) ->
  exists base R, wr_at psegs m base R /\ base <= blk_addr b /\ blk_addr b + blk_size b <= base + R
    /\ 0 <= blk_size b /\ base mod 4096 = 0 /\ R mod 4096 = 0 /\ base + R <= lo /\ 4096 <= base
    /\ (base + R <= 0x10000 \/ 0x60000 <= base).
Proof.
  intros c s m O sp tp lo b E Hb.
  assert (HbL : In b (oblocks O ++ cl_LB c)) by (apply in_or_app; left; exact Hb).
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & LOC & _).
  pose proof (genv_RHEAP _ _ _ _ _ _ _ E) as (st & LB0 & HP & _ & MR & [_ AR]).
  pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
  assert (IN0 : In b LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP | exact HbL]).
  destruct (rblock_inside st LB0 m b MF MR IN0) as (r & g & idx & Hr & Hk & _ & LOB & HIB & BZ & B4K & BCE & BIMG).
  pose proof MR as (WF & _ & _ & _ & _ & SH). destruct (SH _ _ Hr Hk) as [WR _].
  pose proof WF as (_ & WR' & _). destruct (WR' _ _ Hr) as (_ & RAL & _).
  lazymatch type of HIB with _ <= ?B + ?RR =>
    assert (RM : RR mod 4096 = 0);
    [ unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.round_up_pg,
             OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.PGSZ;
      change (4096 - 1) with (Z.ones 12); rewrite Z.land_ones by lia; change (2 ^ 12) with 4096;
      Z.div_mod_to_equations; lia
    | exists B, RR ]
  end.
  split; [exact WR|]. split; [exact LOB|]. split; [exact HIB|]. split; [exact BZ|]. split; [exact RAL|].
  split; [exact RM|]. split; [lia|]. split; [exact B4K | exact BIMG].
Qed.

(** The bytes after an owned block, up to the next 8-aligned address, are readable and below [lo]: they lie in
    the block's region. *)
Lemma g_owned_slack_lo : forall c s m O sp tp lo, genv c s m O sp tp lo ->
  Forall (fun iv => exists sl : list byte, bytes_at psegs m (snd iv) sl /\ (- snd iv) mod 8 <= Z.of_nat (length sl)
                    /\ snd iv + Z.of_nat (length sl) <= lo) (fp_of gaddr O).
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [snd].
  destruct (g_owned_region _ _ _ _ _ _ _ b E Hb) as (base & R & WR & LOB & HIB & BZ & BA & RA & BLO & B4K & BIMG).
  set (e := blk_addr b + blk_size b) in *.
  assert (K : 0 <= (- e) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (KE : e + (- e) mod 8 <= base + R) by (Z.div_mod_to_equations; lia).
  destruct (rwr_at_bytes_exist m e ((- e) mod 8)) as (bs & Lbs & Bbs).
  - destruct WR as (W0 & W1 & W2). split; [lia|]. split; [lia|].
    intros i Hi. replace (e + i) with (base + (e - base + i)) by lia. apply W2. lia.
  - lia.
  - lia.
  - exists bs. rewrite Lbs. split; [exact Bbs | split; lia].
Qed.

(** [law_owned_slack] (gz_error's strlen of the path). *)
Lemma g_owned_slack : law_owned_slack psegs gaddr genv.
Proof.
  intros c s m O sp tp lo E. eapply Forall_impl; [| exact (g_owned_slack_lo c s m O sp tp lo E)].
  intros iv (sl & B & K & _). exists sl. split; assumption.
Qed.

(** An owned block is writable memory (snprintf writes into gz_open's path block and gz_error's message block). *)
Lemma g_owned_cells : forall c s m O sp tp lo (p : gptr) n, genv c s m O sp tp lo -> In (p, n) O ->
  exists jd, rw_cells psegs m (gaddr p) [CB (Z.to_nat n) jd].
Proof.
  ltac2:(KReplay.run1z (kr_t_GzEnv ()) [] "#$_Up%1p%2p%3p%4p'2g0000g001Lg002[S10g003>S11g003\S12Q!s%1g004AS13O1O1S14O1S15O1!s4%6O1S17O1S18g004fQ10Q11Q!sG%S19O1S1:pB1!tA%5HS1;g005hS1<g006HS1=g007VS1>O2S1?O1Q18!s%$>Q1=Q!sL$84S1@!s7$>g009@S1Af9f8f7f6f5f4f3O7g00:[S1BQ1?g00;2S1C!se$>f2f1O4f7O3g00;RS1DQ1;Q!tf%EQ1Eg00;lS1Fg00=;S1Gf:g00>HS1Hf4O1g00?WS1Ig00@7S1Jg00AES1Kg00BSS1Lf3O1f0O2g00C3S1MQ1JO1O3O4i202jdpB0120O2!uv%!s+%i211npB1121f0Q!uN'Q1Af<f;f:!uO'O7Q!uD$Q!u?'!s/$@Q1>f3f2O4!uL$:!uL$CS!ul%CnS1Ng00EES1Of;!sW$<!sZ%O2S1P!sk04f3O4f2O4S1Qf0O6!t<$NQ1OQ1Q!un$Fbf;O1!t/$H@f?f>f=!tp'!sL$CQ!sx25f4O!s|$O1f2f0O:Q1D!uS'D!x++IeS1Rg00J@S1SQ1Gf?f1f0O4Q!s<$KKS1Tf1g00KgS1U!t797f6O4f5O!zG$VO1S1WO2Q1RQ1Tg00MAS1XQ1Wg00M^S1YQ!sI%ZO2Q1X!t:$2S1[!sW-O8S1\Q!sG%Rg00OVS1]!t{%P0S1^!t]$PPS1_Q!|$4Q16!{o%!{u'`O1S1aO2Q1\O3S1b!t4$]!u5$^f0Q!sA-c!tO%Q1[f;!t\'Q1af1O2S1dg00PnS1e!sH%Q!tJ3`!tB/fO2!sM$!tn8!s%Bg00QHS1gQ!~<%!s$ES1hf1O2O2O2S1i!s/%!s$'i221R!{Z$!s3$34base!s6$3O2!x|5!uj$!xr$@!xr+Q1Tf1Q!xh;8f7O4S1jf6!xk%kO1S1l!v\,XQ1lQ1YQ!s?%mO2Q!xX,Q1\Q!s9%RQ!w^&!wI-<O2Q!uE3!u@'!u8%!u,$E!s%$F!u&$Q1HQ1jO1Q1IQ1JQ1KQ1Lf6!~n%Q!~i-!~c'f0!us9B!usJ:f9O4f8!up%nO1S1o!up0o!up$!s?$p!up5p!up;>!up>!t|6C!~:$!t|'2!t|<;f:O4f9!t|%qO1S1r!t|0r!t|$!s?$sO!}Q$2!}Q%t!u,0s!s4&!|Q'2!|Q,!u?1tf?!s_,af!u3$!|L%tQ!|0+hf!zu$u!ud1!uh,!xR3D!xR$!uI'<f;O4!x^2:!x^D!vW'Ef4!vW-4!vW<=f<O4!t8%S1vO1S1w!vW0w!vW$!s?$x!vW%4!vW%y!vW0x!vW24!#4&-z!vZ1yfA!vZ/4!vZ,y!vZ/4O2S1{!vZ5!uZ,Ff5f1!uZ+5!uZ<>f=O4f<!uZ%|O1S1}!uZ0}!uZ$!s?$~!uZ%5f1O2S20!uZ0~!uZ25!uZ-21!sA$!{U%TQ20fB!uZ/5!uZ+20!uZ/5!uU7!y'1H!y'0@f?!y'4>!y'A!vI$Hf7f3!vI+8!vI<Af@O4!t2%S22O1S!#6J$!vI'23Q1YQ!s?%!w~$Xf8!wo$25!vI/!sB%!vI-8!vI/6!sA$z!vI'5fE!vI/8!vI,5!vI/8!xx:Tf9!uD<BfAO4f@!uD%7O1S28!uD08!uD$!s?$9!uD%9f5O2S2:!uD09!uD29!uD/;Q1RQ!xm&TQ2:fF!uD/9!uD,:!uD/9!xeCL!xe0DfCO4S2<!xh2B!xhATf;!v932<fBO4O1O1!v#/!v^;EfDO4fC!v^%=O1!vM$=O1S2>!vM%<f8O2S2?!vM0>!vM2<!vM/@!vM$6!vM'?fI!vM/<!vM,?!vM/<!xi9!u2?FfEO4fD!u2%A!u2&AO1S2!}P$Xf=f9O2S2C!u20B!u22=!u2/D!u2$;!u2'CfJ!u2/=!u2,C!u2/=!xWAP!xW0HfGO4S2E!xW2F!xWB!v#62EfF!us%F!us&F!xc%Xf?f;!vb/\Q1Y!vb9IfHO4fG!yG0!v8'@!v8/G!v8$@!w\+f@f<O2S2HfM!vA/@!vA,H!vA/@!xK9!tg=JfIO4fH!tg8A!tg/I!tg$D!tg,Af=O2S2JfN!tg/A!tg,J!tg/A!x$?T!x$0LfKO4S2K!x$2J!x$D!u\42KfJ!uP8D!uP/L!uP$G!uP,Df@O2S2MfQ!uP/D!uP,M!uP/D!w74!t4'E!t4/N!t4$I!t4,EfAO2S2OfR!t4/E!t4,O!t4/E!v\=X!v\0PfO!#:v3N!vYA!t~'G!t~/P!t~$L!t~,HfDO2S2QfU!t~/H!t~,Q!t~/H!v21!uu%!so%IfEO2S2RfV!so/I!so,R!so/I!um;\!um0TfS!um4R!um@!uX%!ta%LfHO2S2SfY!ta/L!ta,S!ta/L!x\0!sg$MfIO2S2TfZ!sg/M!sg,T!sg/M!uH9`!uH0XfW!uH4V!#4lDfOfKO2f\!tV/P!tV+1XfP!uN%!t\,P!uC1a!{]%!sU'Q!u<%!sU,Q!u17d!u10\f[!u14Z!u1DafS!tG/T!u,%!tG,T!tt/\!zE/XfUfQO2g00Qm!#SU&!#^3$2U!s6$6O1S2VO2S2WO2!{T$!sl'0O2S2Xg00RJS2Yf0fRO2!sp$RfS2Z!|&$:g00S?S2[Q1Gfhg00T<S2\Q1XfWf1O2!#Yb%UDS2]!#]6$2^O3O1!#[|&41ipB11!#CP$SQ1Gfgf^f]O4fM!tR&WO2S2_!uC,XfTO2Q!ty-2XQ!tj$U!ux$!te'Q!t`%kQ!t[%Z!t['Q!tN/!tI,!t+'Y!vX$!t+6V!t+7l!t+&[!t+>!uM&kfbfaO4!zG+[fW!t79Y!t77o!t7&^!t7>g00UfS2`!vV&e!uM/efd!t<&S2a!t?2eO2O2S2b!tB3p!tB&g!#Kk$c!tE:S2d!y%$VAS2efY!#5|%!tQ$Y!s0'!s;$S2f!s4'^f[!s9$!#az0g00W2Q2UQ!zK%gQ2YQ1\Q2UO2S2h!sb&2VO2!s?'W!sf'S2i!s/'j!sN'!s\$kg00WZS2lg00X6!t&%f1O3pB0!z=$52Ha!|w$5S2mQ2kQ2l!sf'W!tk-!sF$nQ2ef`!#JZ$3S2oQ!uF/a!uF0S2pf2g00XZS2qg00Y4S2rg00YZ!ti'O2Q2heS2sO1S2tQ2i!w[$>Q1Ig00Z;S2ug00ZgS2vg00[SS2w!#`J$\<S2x!s1&eS2yQ2yg00]DS2z!~1%{O2S2|Q!sV$Q!sQ$Q2yQ!sD$2S2}!s9'zO2S2~O3S30!}W$]cS31!#4/$2uO1O3S32Q1;!s3$g00^OS33!tE%^mS34Q1>f2O2S35f1g00_KS36Q1>O1O4g00_iS37!s5$g00`GS38g00`kS39!s;'aVS3:g00b5S3;Q3;g00bUS3<g00c5S3=Q!sQ&Q3:Q!sG$Q!sB%YS3!#eH%dDS3?!vP$aO2S3@g00dgS3Ag00eNS3B!sA$!#5@%2S3C!tg$f1S3DO7Q2]Q3;O1Q38!t77Q!tN9Q!tI$Q3CQ3AQ!t/&3O2S3EO4Q3DO7S3F!t$,!si@!u/%\O2S3G!st$!si,HO8O8g00fQ!sg,<O2S3Ig00g3f0f2Q!yj$geS3Jg00hES3KO2Q1]Q!s6%ef0f2O2Q3KO3dg00iQ!t<%f1O3O4S3Li264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!|6$9i2:4__x!#\I$:!zt'dQ1Tf2f1!~Y+!y3$M!~</!|U$9!s+$:f0fcfkf?fWO4i2;7__arith!t>$;i2<6__sat4!s6$<i2=!s6%2!s6$=i2>!s6%3!s6$>!sL'?!s<%5!s6$?Q2`Q2aQ2dQ2gQ2jQ2mQ!}x%!#4$$S3N!tx&[O2!~$0]!#4H5S3OQ2oQ2pf3Q2sO1!}f-!x?%!|:+Q!|5$!s+'!|6$4O2f2Q!|-+S3Pf1!sA&!yU$QO4S3RQ!|@&!zRWg00j0S3S!tB$EQ3CO3S3T!yo$!s:%!zk%g!{t+U!s9'4O2S3VO3S3W!z@+X!|,aWQ!};$jS!{P,2UO2Q17O3S3Y!t5&!|7J!u;%!s['O8O8Q3IQ3L!zy%!zm%!zd%!z\%!zT%i2@4__x3!s4$@i2A4__x!#B/$A!w~0!#;c$0!zv%Xf2!wW%Z!{+&Xf3f4!#=;'TQ3Z!#8d0!{;2!s+$@!s+$Af0f_fcfjfkfSf7O!tx%;!zX%!{+%!zz/!zp&1>Q2bQ3NQ3O!zs3bQ1af:O3!zh0c!zh0Q!#9=/>!#7p&!zW35f1Q3QO4!z-,!wG@!yj+S!y~%k6S3[Q!#5]%EO3Q3UO3O3g00kY!sT'C!s;%!xW&!wvF!wn%!u1-!#N2$Xf0Q1Xg00l@S3\!#u;$f!#H\%Xf1!s1$3!wH5f0f7fmfeO3!w<-<!w<=!t;'_Q1XQ3\fgf_O2!#rl$Q2c!uR$l]S3!sM'`!sM&hf`!t]%S3^!#CK$!#Av1rQ2\f0!#Al,i2B1z!ub$Bf3Q3^Q2ef\!#Af-\!#491^!#495!y03cQ1af;!y02d!y0A!s%%IQ2uQ2v!#>i3{O1S3_O2S3`!sB'|Q!#>j$aO3Q!#>e$!sc:3_O1S3bO2Q30!sR+!#?9&O3!zK3Pf1!#6%/5O2f3!#6%+!zd/8!#>Q9m9S3c!#4UU!#<f$U!zd+!sS@Ug00m]S3d!#6I,!#M\&O2S3e!#4O&!#?Aa!||+eO3!#7e,CQ3V!|_,!t0C!#?k,!v7]!tG%[!t^'C!~H&S3f!vPIfQ3dQ3V!v6+O8!#7cJ!~k%!#7S$i2C4__x5!s4$CQ!{$3RQ3MQ2Yf2f4!~t%T!~w%5!#7u&!s='f3f!#R|-!}x&3f4O2f5O2S3g!#Js$3gf6!}#3!#87@!s+$Cf0fmfbf8fffnf7fVfZO8!#4'F!tv%hf2O2f0O6i2D1H!s@$Di2E2Hi!un$E!s+$4O4O4i2F2W!#BY$Fi2G2W!#Bs$G!#5r$n20010!s#$12!s/&!sF$Di2H2W!s2%H!sR+1!sR3!#Q`%ff]f\O4g00nDp,4CE__!#TC$f0Q2efR!#Av%!#NO%fR!#4c1T!#Av7iQ2efW!sa&jQ2_!sZ0!#PD$S3kO2S3l!s`1m!xY$!#:k24Q1>f1O2!#AmCH!{t,H!z?CS3nQ1>Q2X!uQ&1!#Oi/9S3of0f`fEO!#E`$;i2I!#EJ$0!s6$Ii2J!s6%1!s6$JQ3hQ3iQ3jQ3mg00ogS3pfX!#8@$!#8{%>Q1aQ1\O3O1S3q!s9%fYQ1Xg010HS3rQ1ag010eS3s!vE&O2Q3k!#;A%000g011BS3t!sD$Q2qQ2rg011i!#S,'1aO2eS3u!$#B$3l!{O$k!sq&g012OS3vg012kS3wfZ!wQ&xeQ3xQ3p!w{&Q!tk+X!|L$rQ1aQ3s!uD&O2Q1^!s2&S3y!tk,Q3t!s=$Q!tM'!xa%3y!|~&y!uH+vQ3w!xv+zeQ3zQ!#:LF3b!#7$${Q!#:;;3{!s/'`Q2}O3!#:6?!#HVBg014@S3|!#G?Y!#Oa&fO2S3}!#6IH!sX%hO2S3~!#:S/!#9db@!#;I0!srC!#J6aU!#RG/!sr,!viW!#J5$!v^J~!tG0!#:%&!#:'T!zN1e!#J0%!#eY$u!#9t%af3!#JJ'1Xf4f5O2S40!#9{$5!sC%!s`$4!$&~&{!#9d9!#J{@[f_fffgf:f;fOfS!#9d&!#gF+f!#a6$!#gF+fO2O2ei2K2H!#S^$Ki2L2H!#GJ$Li2M2H!#5+$Mi2N2H!#4p$Ni2O2H!#54$O!#:7$!#5@$!#56$O7!#i`,RQ1]g014dS41g015CS42Q19f0O2S43Q1Lf^!#g3$15cS44Q1Gfhf_f0O4O2i2P2bs!w,$PO2!s{2Q41Q!sg%_O1O3Q!sb%if`!sb%!s\%!#k92jfa!#k#/`!#k#@!t94a!t9-kfb!t9%!sK-!uQ$1O2Q1Lfb!sR-lfc!$2J$!t]1nfe!t]0d!#szB!t2+!yI$!sW$!t2+offf4O4g0171!t40qfh!t40g!t4;f5Q3!t2-!zc$5Q41!sn6f0f6!si61g017KQ1Gfpfgf5Q2`!tk&!s5$O!#il&pfgg018bS46Q45O1S47O4f0g019BS48!tA$LffO1!s0$S!tK'46f0O1!t9'Q48Q1>ff!}-$!sJ'f0!sE&Bf9Q46!sm&O1g019`ffg01:>!vg'5!sD'3!#<b%47g01:eS49Q1\!|%$3S4:g01;B!tW$!s`&O1!t$$]!#3a$41Q!{@$;g!sl'6f!sI%!#OL%!sZ$f1f0!{L$<D!#BH$O3i2Q1y!tz$Qi2R1x!s1$RQ45Q47Q2q!t_%!xU%fO!tL$!tf%0!{C&RS4;ff!uQ$<g!sE$1!#44&LQ1>f0!sw'6Q4;g01=Lffff!t$%!uS$<O<!zS$!uY$>9!xd&6O2S4<O1!#=&%46Q4<O1O2g01>^Q1\fh!#4\%R!#?/$!s6%]!tn,hO2S4=fhO!$6z'fhQ1\!sL,=!#@h$2O2!sX&iO!#S/$ef_!#?<$!#BF$_O2Q2p!#Qc&e!#Qu%!sC&d!#E61f!#E65Q3nQ3of0fmfR!#B{&!#4Q$!s+$=i2S2z!#4u$S!#4{$i2T4cstr!s4$Ti2U4Lbs!sH%UO2O6Q45f1O6O4O!yS'!s5%i2V3B!#4Y%Vi2W3L!s3&W!#HRB!#4V$!sL712R000i2X1e!tO$Xi2Y2WA!s2$Y!#3P2g!#yB/_f^!#yB3]!#3b<ei2Z4BIMG!s7$Zi2[3B4K!s3$[!#J6<!u6%i2\3BLO!s3$\!sSE]2RA!s2$]!sRE^2B!sR%^!sRE_2BZ!s2$_!sRE`3HIB!s3$`!sSEa3LO!sS%a!sSEb2W!$O9$b!sRC!s+$2!sL7!xe%!sL-3!sL?!y-%c2Hb!s2$ci2d3Hin!s_$di2e1!#P5$!$Pg$1i2f1!vq%fi2g2bp!s2$g!t/%i2h1pi2i1b!zF$12h01!t9%i12!uy%hi2j2lo!s2$ji2k2t!sh%ki2l2s!s2%li2m1!x~%mi2n1m!s1$ni2o1!{y%oi2p1c!s1$po").
Qed.

End WithCeiling.
