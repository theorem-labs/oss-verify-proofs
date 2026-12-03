(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzReadContractsA GzKeepA WalkA KitA
  RtCalleesA GzReadKitA GzLookKitA PGzlookA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzLibContractsA GzErrno14A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Calls IA_CallsReset.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** malloc's two call sites in gz_look are allocation sites the unwinder knows. *)
Lemma glA_site1 : In GLK_M1 ALLOC_RAS.
Proof. unfold GLK_M1, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.
Lemma glA_site2 : In GLK_M2 ALLOC_RAS.
Proof. unfold GLK_M2, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

(** A small malloc's charge (RT_iface's flat 2^27 up to 64512 bytes), the inflate state's among them. *)
Lemma glA_mc_small : forall n, n <= 64512 -> mcost n = 134217728.
Proof. intros n Hn. unfold mcost. destruct (Z.leb_spec n 64512); [reflexivity| lia]. Qed.
Lemma glA_mc_state : mcost GIA_STATE_SIZE = 134217728.
Proof. apply glA_mc_small. unfold GIA_STATE_SIZE. lia. Qed.

Definition glA_ret_fc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (fc : bv 32) (m' : mem)
    (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) fc None m' (seg_rom asegs).

Definition glA_memset_fc (RT : rt_sig) (entry : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d n : Z) (c : byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 (bv_unsigned c) -> a2 = Z_to_bv 64 n ->
  0 <= d <= 2^47 -> 0 <= n < 2^40 -> checked_dst RT Σ m sp d n ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc entry m)))
    (ASTA RT Σ PMc (fun ms => exists m', glA_ret_fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 d) fc m' ms
                      /\ rt_after RT Σ (bv_unsigned sp) lo m m'
                      /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) d n m m'
                      /\ bytes_at asegs m' d (repeat c (Z.to_nat n)))).

(* ---- GzR.LookKit14's reset kit, at asegs ---- *)
Lemma kit_disj_forall : forall W a n, Forall (fun jv => a + n <= fst jv \/ snd jv <= a) W -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H; cbn; [exact I|].
  apply Forall_cons_iff in H. destruct H as [H1 H2]. cbn [fst snd] in H1. split; [lia| apply IH; exact H2].
Qed.

Section Kit.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Local Notation own := (owned dblocks iblocks).

Lemma kit_kx_owned : forall O sp Kx, owned_in addr O Kx -> kx_off addr O sp Kx.
Proof.
  intros O sp Kx H. unfold kx_off, owned_in in *. eapply Forall_impl; [| exact H].
  intros iv Hiv. left. constructor; [exact Hiv| constructor].
Qed.

(** The handle an inflateReset arm returns, from the handle [g] it starts with and the reset stream state [i]. *)
Definition reset_of (g : G) (i : IS) : G :=
  set_direct 0 (set_junk (if g_junk g =? -1 then 0 else 1) (set_how GZIP (set_z (ZInf i) g))).

Ltac kit_rec g :=
  destruct g as [gself [gxh gxn gxp] gmode gfd gpath gsize gwant [gip gid] [gop god] gdirect gjunk ghow gagain gstart
                 geof gpast glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [reset_of set_z set_strm set_direct set_junk set_how g_self g_x g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm
       s_src s_ain s_nout s_aout s_z b_ptr b_data x_have x_next x_pos] in *.

Lemma own_reset : forall (g : G) i i', s_z (g_strm g) = ZInf i -> iblocks i' = iblocks i ->
  own (Some (reset_of g i')) = own (Some g).
Proof.
  intros g i i' Hz Hb. cbn [owned]. unfold gz_allocs, gz_owned, z_allocs. kit_rec g. subst gz.
  rewrite Hb. reflexivity.
Qed.

Lemma ok_reset : forall (g : G) i, gz_ok g -> g_mode g = GZ_READ -> gz_ok (reset_of g i).
Proof.
  intros g i H Hm. unfold gz_ok, out_live, in_int in *. kit_rec g. subst gmode.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & Hag).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ (conj _ (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - unfold GZIP. lia.
  - intros [Hs _]. apply H23. split; [exact Hs| left; reflexivity].
Qed.

Lemma fields_reset : forall (g : G) i inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (reset_of g i) inp outp nxt start skip ni no GZIP eof past rst ao.
Proof.
  intros g i inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8) Hm.
  unfold out_live, comp_live in *. kit_rec g. subst gmode.
  refine (conj F1 (conj _ (conj _ (conj _ (conj F5 (conj F6 (conj F7 (conj _ _)))))))).
  - intros [Hs _]. exact (F2 (conj Hs (or_introl eq_refl))).
  - intros [Hs _] Hh. exact (F3 (conj Hs (or_introl eq_refl)) Hh).
  - intros Hm. destruct (F4 Hm) as (E1 & _ & E3 & E4). exact (conj E1 (conj eq_refl (conj E3 E4))).
  - intros (_ & Hw & _). exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
  -
    intros Hw. exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
Qed.

(** The empty-read invariant after a 'G' handle's first look (junk -1 to 0). *)
Lemma er_reset : forall (g : G) i, gz_er (Some g) -> g_mode g = GZ_READ -> g_size g <> 0 -> g_junk g = -1 ->
  gz_er (Some (reset_of g i)).
Proof.
  intros g i H Hm Hs Hj g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  clear H. kit_rec g. subst gjunk. cbn [Z.eqb Pos.eqb].
  refine (conj (or_intror (conj eq_refl (conj eq_refl Hs))) (conj (or_intror (or_introl eq_refl)) (conj H3 (conj H4
         (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj _ (conj _ (conj H12 (conj H13 (conj (or_intror eq_refl)
         (conj _ _))))))))))))))).
  - intros E. exfalso. exact (Hs E).
  - intros _. exists i. reflexivity.
  - intros E. destruct (H15 E) as [E1 _]. exact (conj E1 eq_refl).
  - (* (R) slot 16: a reset handle has again 0 *)
    first [reflexivity | exact H16].
Qed.

(** What a handle owns besides its block and its stream's blocks. *)
Definition noz (g : G) : list (ptr * Z) :=
  (buf_allocs (g_in g) ++ buf_allocs (g_out g)) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g.

Lemma ivs_disjoint_app_sep : forall L1 L2, ivs_disjoint (L1 ++ L2) ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) L2) L1.
Proof.
  induction L1 as [|a L1 IH]; intros L2 H; [constructor|]. cbn [app ivs_disjoint] in H. destruct H as [Ha H].
  constructor; [| apply IH; exact H]. apply Forall_app in Ha. exact (proj2 Ha).
Qed.

(** Each of them misses the state block and every block of the stream. *)
Lemma noz_sep : forall g : G, g_size g <> 0 -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => (snd iv <= addr (g_self g) \/ addr (g_self g) + GZ_STATE_SIZE <= fst iv)
                    /\ Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr (z_allocs dblocks iblocks g)))
         (fp_of addr (noz g))
  /\ Forall (fun jv => addr (g_self g) + GZ_STATE_SIZE <= fst jv \/ snd jv <= addr (g_self g))
            (fp_of addr (z_allocs dblocks iblocks g)).
Proof.
  intros g Hs H. unfold gz_fp, gz_allocs, gz_owned in H.
  replace (g_size g =? 0) with false in H by (symmetry; apply Z.eqb_neq; exact Hs).
  assert (EL : fp_of addr ((buf_allocs (g_in g) ++ buf_allocs (g_out g))
                 ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                 :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                 ++ z_allocs dblocks iblocks g)
               = fp_of addr (noz g) ++ fp_of addr (z_allocs dblocks iblocks g)).
  { unfold noz, fp_of, msg_allocs. rewrite <- map_app. f_equal. rewrite <- !app_assoc. reflexivity. }
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
           :: fp_of addr ((buf_allocs (g_in g) ++ buf_allocs (g_out g))
                 ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                 :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                 ++ z_allocs dblocks iblocks g))) in H.
  rewrite EL in H. cbn [ivs_disjoint fst snd] in H. destruct H as [Hself H].
  pose proof (ivs_disjoint_app_sep _ _ H) as Hz. apply Forall_app in Hself. destruct Hself as [Hs1 Hs2].
  split; [|exact Hs2].
  rewrite Forall_forall in Hz, Hs1 |- *. intros iv Hiv. split; [| exact (Hz iv Hiv)].
  pose proof (Hs1 iv Hiv). cbv beta in *. lia.
Qed.

Lemma in_noz_in : forall (g : G) pi, b_ptr (g_in g) = Some pi ->
  In (addr pi, addr pi + zlen (b_data (g_in g))) (fp_of addr (noz g)).
Proof.
  intros g pi E. apply (in_fp addr (noz g) (pi, zlen (b_data (g_in g)))). unfold noz, buf_allocs. rewrite E.
  left. reflexivity.
Qed.

Lemma in_noz_out : forall (g : G) po, b_ptr (g_out g) = Some po ->
  In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (noz g)).
Proof.
  intros g po E. apply (in_fp addr (noz g) (po, zlen (b_data (g_out g)))). unfold noz. apply in_or_app. left.
  apply in_or_app. right. unfold buf_allocs. rewrite E. left. reflexivity.
Qed.

Lemma in_noz_path : forall g : G,
  In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (fp_of addr (noz g)).
Proof.
  intros g. apply (in_fp addr (noz g) (fst (g_path g), zlen (snd (g_path g)) + 1)). unfold noz.
  apply in_or_app. right. left. reflexivity.
Qed.

Lemma in_noz_msg : forall (g : G) p bs, g_msg g = Some (p, bs) ->
  In (addr p, addr p + (zlen bs + 1)) (fp_of addr (noz g)).
Proof.
  intros g p bs E. apply (in_fp addr (noz g) (p, zlen bs + 1)). unfold noz, msg_allocs. rewrite E.
  apply in_or_app. right. right. left. reflexivity.
Qed.

(** A callee that keeps the handle's arrays (besides its stream's blocks) keeps [gz_mem]. *)
Lemma gz_mem_keeps_noz : forall (m m' : mem) (g : G) inp outp ni nxt start skip no how eof past rst ao K,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  g_size g <> 0 -> (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps asegs K m m' -> (forall iv, In iv (fp_of addr (noz g)) -> In iv K) ->
  gz_mem asegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros m m' g inp outp ni nxt start skip no how eof past rst ao K Hf (Hin & Hout & Huser & Hpath & Hmsg) Hs Hsrc HK HKi.
  destruct Hf as (Fi & Fo & _).
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (noz g)) -> n = Z.of_nat (length bs) ->
                u8arr asegs m (addr p) (gz_bytes bs) -> u8arr asegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hi En Hu. eapply u8arr_agree; [exact Hu|].
    eapply keeps_agree_iv; [exact HK| apply HKi; exact Hi| lia|]. unfold gz_bytes. rewrite length_map. lia. }
  split; [|split; [|split; [|split]]].
  - intros _. destruct (Fi Hs) as (p & Ep & ->).
    apply (T p (zlen (b_data (g_in g)))); [exact (in_noz_in g p Ep)| unfold zlen; reflexivity| exact (Hin Hs)].
  - intros Hol. destruct (Fo Hol) as (p & Ep & ->).
    apply (T p (zlen (b_data (g_out g)))); [exact (in_noz_out g p Ep)| unfold zlen; reflexivity| exact (Hout Hol)].
  - intros Ha. specialize (Huser Ha). destruct (Hsrc Ha) as (off & Es). rewrite Es in Huser |- *. exact Huser.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1));
      [exact (in_noz_path g)| rewrite <- zlen_app1; reflexivity| exact Hpath].
  - intros p bs Em.
    apply (T p (zlen bs + 1)); [exact (in_noz_msg g p bs Em)| rewrite <- zlen_app1; reflexivity| exact (Hmsg p bs Em)].
Qed.

(* ------------------------------------------------------------------------- *)
(* The relation after head writes                                            *)
(* ------------------------------------------------------------------------- *)

Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

(** [GzRFrame.gz_rel_hz] for a read handle whose pending input may stay ([s_ain] and [s_src] as [g]'s) and whose
    direct flag and stream may change (the stream's state at [g'] given before the writes, its blocks [g]'s). *)
Lemma rel_hd : forall m m' (g g' : G) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
                      nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0,
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g' ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch (hz_iv addr g) m m' -> wmono asegs m m' ->
  rw_cells asegs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  rw_cells asegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  (s_ain (g_strm g') = 0 \/ (s_ain (g_strm g') = s_ain (g_strm g) /\ s_src (g_strm g') = s_src (g_strm g))) ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> z_allocs dblocks iblocks g' = z_allocs dblocks iblocks g ->
  g_size g' = g_size g -> g_mode g' = GZ_READ -> g_mode g = GZ_READ ->
  gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0
         Hf Hmem Hz Hdisj Hrng Hmu Hwm Hhead' Hzs' Hf' Hain Eself Ein Eout Epath Emsg Ez Esize Emode' Emode.
  assert (Efp : gz_fp addr dblocks iblocks g' = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned. rewrite Eself, Ein, Eout, Epath, Emsg, Ez, Esize. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. intros [Hs _]. split; [rewrite <- Esize; exact Hs| left; exact Emode]. }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. rewrite Esize in Hs. rewrite Ein. destruct (Hfi Hs) as (p & Ep & ->).
      apply (u8arr_owned_hz asegs addr dblocks iblocks g m m' p (zlen (b_data (g_in g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))).
        apply in_owned_in; [exact Hs| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hin. exact Hs.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (p & Ep & ->).
      apply (u8arr_owned_hz asegs addr dblocks iblocks g m m' p (zlen (b_data (g_out g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_out g)))).
        apply in_owned_out; [exact (proj1 Hol)| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hout. exact Hol.
    - destruct Hain as [E0|[Ea Es]].
      + rewrite E0. intros Hc. exfalso. apply Hc. reflexivity.
      + intros Ha'. rewrite Es. rewrite Ea in Ha' |- *. specialize (Huser Ha').
        destruct (s_src (g_strm g)) as [off|bs off]; [rewrite Ein; exact Huser|].
        destruct Huser as (ua & Eni & Hb & Hsep & Hua & Hub & Ho & Hob).
        exists ua. split; [exact Eni|]. split; [| split; [rewrite Efp; exact Hsep| tauto]].
        pose proof (proj1 (Forall_forall _ _) Hsep _ (in_gzfp_self addr dblocks iblocks g)) as Hs0.
        cbn [fst snd] in Hs0.
        eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold hz_iv. cbn [disjoint_from].
        unfold gz_bytes, zlen, GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. rewrite length_map. split; [lia| exact I].
    - rewrite Epath.
      apply (u8arr_owned_hz asegs addr dblocks iblocks g m m' (fst (g_path g)) (zlen (snd (g_path g)) + 1));
        try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (fst (g_path g), zlen (snd (g_path g)) + 1)).
        apply in_owned_path.
      + rewrite <- zlen_app1. reflexivity.
    - intros p bs Em. rewrite Emsg in Em.
      apply (u8arr_owned_hz asegs addr dblocks iblocks g m m' p (zlen bs + 1)); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
      + rewrite <- zlen_app1. reflexivity.
      + apply (Hmsg p bs Em). }
  split.
  { unfold gz_zstate in Hz |- *.
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from (hz_iv addr g) (fst iv) (snd iv - fst iv)) (fp_of addr l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply (owned_sep_hz addr dblocks iblocks g iv Hdisj).
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g')) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia|exact I].
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| |].
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. rewrite <- Ez. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| |].
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. rewrite <- Ez. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

End Kit.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Variables (cpc_of cstack_of : gz_callee -> Z).
Variable init2_stack : Z.
Hypothesis Hpc : pc_of FGz_look = GLK.
Hypothesis Hpca : pc_of FGz_avail = GZ_AVAIL_A.
Hypothesis Hcpcm : cpc_of CMalloc = e_malloc.
Hypothesis Hstk : 96 + RT_STACK <= stack_of FGz_look /\ 96 + stack_of FGz_avail <= stack_of FGz_look
                  /\ 96 + cstack_of CMalloc <= stack_of FGz_look /\ 96 + init2_stack <= stack_of FGz_look.
(** zlib 1.4: gz_look calls inflateReset (0xa438c) on a handle whose buffers exist.  Its stack budget, inside gz_look's 96-byte frame (1.4's frame is still 96), as plain PLook's [Hsr]; an
    instance takes [xs XAInflateReset], under GzStackA's [leafA]. *)
Variable reset_stack : Z.
Hypothesis Hsr : 96 + reset_stack <= stack_of FGz_look.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** gz_look takes no fake frame of its own; its credits and live chunks are its two mallocs', inflateInit2_'s and
    gz_avail's. *)
Hypothesis Hres : (fk_of FGz_avail <= fk_of FGz_look)%nat /\ 0 <= cr_of FGz_avail
                  /\ 2 * 134217728 + mcost GIA_STATE_SIZE + cr_of FGz_avail <= cr_of FGz_look
                  /\ (3 + lv_of FGz_avail <= lv_of FGz_look)%nat.
(** The instance laws, as in PGzgetcOkA: [law_A_keep], 8-aligned owned blocks, the owned blocks below the stack, the
    stream relations framed at [asegs], and the file behind the handle kept by a call that frames the client (plain
    PLook's [rd_frame]). *)
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
(** Gap (e): the want bound, gz_ok's seventh clause. *)
Lemma glA_want : forall g : G, gz_ok g -> g_want g <= 32256.
Proof using. intros g (_ & _ & _ & _ & _ & _ & Hw & _). exact (proj2 Hw). Qed.
(** The callees. *)
Hypothesis MALLOCA : malloc_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis FRESHA : gfresh_specA gops nstep.
Hypothesis INIT2A : iinit2_specA gops init2_stack addr zri i_tin i_tout iblocks env frame cl_live cl_frames RT nstep.
Hypothesis MEMSETA : glA_memset_fc RT e_asan_memset.
(** zlib 1.4: inflateReset(strm) by GzIA.IA_CallsReset's [ireset_specA] (plain PLook's [IRESET], ASan's call). *)
Hypothesis IRESETA : ireset_specA gops reset_stack addr zri i_tin i_tout iblocks env frame cl_live cl_frames RT nstep.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rpos := (GzReadContracts.rd_pos asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rlive := (GzReadContracts.rd_live asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA asegs node nstep obsF).

(** [GzLookKitA.gk_zcont] / [gk_model_z] with the continuation as gz_look on the new handle (1.4: it goes to the
    direct / junk test). *)
Definition glA_zcont (g : G) (pi po : option ptr) (s2 : St) (Q : G * Z -> St -> config -> Prop) (c2 : config) : Prop :=
  match pi, po with
  | Some i, Some o =>
      implMA (gfresh gops i (g_want g)) s2 (fun inb s3 c3 =>
        implMA (gfresh gops o (g_want g * 2)) s3 (fun outb s4 c4 =>
          implMA (gi_init2 gops) s4 (fun ri s5 c5 =>
            match ri with
            | inl is => implMA (gz_look gops gfuel (set_z (ZInf is) (gk_gb g i o inb outb))) s5 Q c5
            | inr _ => False
            end) c4) c3) c2
  | _, _ => False
  end.

Lemma glA_model_z : forall (g : G) s (Q : G * Z -> St -> config -> Prop) c,
  g_size g = 0 -> 0 < g_want g ->
  implMA (gmalloc gops (g_want g)) s (fun pi s1 c1 =>
    implMA (gmalloc gops (g_want g * 2)) s1 (fun po s2 c2 => glA_zcont g pi po s2 Q c2) c1) c ->
  implMA (gz_look gops gfuel g) s Q c.
Proof.
  intros g s Q c Hsz Hw H. unfold gz_look. rewrite Hsz. change (0 =? 0) with true. cbv beta iota.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). apply (gk_gbind gops gbind_mbind nstep Hnobs).
  eapply implMA_mono; [exact H|]. intros pi s1 c1 H1. cbv beta.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H1|]. intros po s2 c2 H2. cbv beta.
  unfold glA_zcont in H2.
  destruct pi as [i|]; destruct po as [o|]; cbv beta iota in H2 |- *; [| contradiction H2| contradiction H2|
                                                                       contradiction H2].
  apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H2|]. intros inb s3 c3 H3. cbv beta zeta.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H3|]. intros outb s4 c4 H4. cbv beta zeta.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H4|]. intros ri s5 c5 H5. cbv beta.
  destruct ri as [is|e]; cbv beta iota in H5 |- *; [| contradiction H5].
  apply (gk_gret gops gret_mret nstep). cbv beta iota.
  pose proof H5 as HL.
  unfold gz_look in HL. replace (g_size (set_z (ZInf is) (gk_gb g i o inb outb)) =? 0) with false in HL
    by (symmetry; apply Z.eqb_neq; cbn; lia).
  cbv beta iota in HL. apply (gk_gbind_gret gops gret_mret gbind_mbind nstep) in HL. cbv beta iota in HL.
  unfold gk_gb in HL. exact HL.
Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Variable Σ : rts RT.
(** The budgets of gz_avail ([crA], [lvA]) and of gz_look ([crL], [lvL]), and gz_avail's contract at its budget: the
    table's entries and [gz_avail_stmtA] for [gz_look_okA]; 0 and [gz_avail_stmt2A] for [gz_look_ok2A]. *)
Variables (crA crL : Z) (lvA lvL : nat).
Hypothesis AVb : forall (g1 : G) (file : Z), g_size g1 <> 0 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep (pc_of FGz_avail) (stack_of FGz_avail) (fk_of FGz_avail)
    crA lvA (owned (Some g1)) (gz_avail gops gfuel g1) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rlive g1 file s m a0 /\ errno_cellA m) (fun _ _ _ _ => [])
    (fun r s' m' a0' => rpos g1 file r s' m' a0' /\ errno_cellA m').
Hypothesis HbN : 0 <= crA <= crL /\ (lvA <= lvL)%nat.
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : bv_unsigned sp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_look.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGz_look <= FRAMES_MAX)%nat.
Hypothesis HcrE : crL <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lvL <= LIVE_MAX.
Hypothesis HgfE : gzh sE mE A (Some g).
Hypothesis Hmode : g_mode g = GZ_READ.
Hypothesis Her : gz_er (Some g).
Hypothesis Hrok : rd_ok rd_eof (Some g) sE.
Hypothesis Hhave : x_have (g_x g) = 0.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.

(** gz_look's contract's post at this call. *)
Definition glA_Q (r : G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post asegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (Some (fst r)))
                    (fun r s' m' a0' => rpos g A r s' m' a0' /\ errno_cellA m') r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - crL <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvL)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

Lemma glA_facts : 0 < A /\ A + 248 < 2 ^ 47 /\ 0x7fff7f800000 <= lo /\ lo <= bv_unsigned sp - 96
                  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= bv_unsigned sp - 96.
Proof using HAlo HgfE HfkE HlenE HcallE HartE HbN lvL lvA crL crA mE sE Hres lv_of cr_of fk_of AF iblocks dblocks i_tout i_tin d_tout d_tin zri zrd Hstk init2_stack cstack_of stack_of St.
  pose proof HgfE as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA0 & _). pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _ & _ & _).
  split; [exact HA0|]. split; [ul|]. split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|].
  split; [exact LOW| lia].
Qed.

(** 1.4: errno's cell at any env of this caller (law_errno_cellA at tp = TP_A). *)
Lemma glA_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** 1.4: a gz_look-frame cell (at or above lo) is outside errno's cell (below lo, errno_cell_lawA). *)
Lemma glA_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof using HenvE law_errno_cellA.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

(** The gz_avail call at a config at its entry (gz_look's frame pushed, the handle [g1] at [A]), and gz_look's
    return: the contract's post. *)
Lemma glA_avail : forall (Σa : rts RT) (PMa : Model -> Prop) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x8 x9 x10 : word) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR (wz GLK_AV) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz A)
                            a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 68)) x4 (wz ((A + 64) ≫ 3 + SHB)) (wz SHB)
                            (wz ((A + 68) ≫ 3 + SHB)) x8 x9 x10 s11 t3 t4 t5 t6)
                         F (wz GZ_AVAIL_A) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σa m ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 ->
  same_pos g g1 -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - (crL - crA) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvA <= length (rt_live RT Σ) + lvL)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  implMA (gz_avail gops gfuel g1) s
    (fun z s' c' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ implMA (mret z) s' glA_Q c') cf.
Proof using HAlo HA8 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE HbN AVb Hres lv_of cr_of fk_of AF Hlaws client Hstk Hpca init2_stack cstack_of stack_of pc_of law_errno_cellA.
  intros Σa PMa g1 s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x8 x9 x10 cf Hfd Hms HA FR Henv HART Hfr
         Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 Hcr1] & Hlv1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (AVb g1 A Hsz1) as AV. unfold call_contract_A in AV. rewrite Hpca in AV.
  eapply implMA_mono.
  { eapply AV.
    - exact Henv.
    - cbv beta. split; [split; [split; [exact Hgf| reflexivity]|]; split; [exact Hm1|]; split; [exact Her1| exact Hrok1]|].
      exact (glA_eca _ _ _ _ _ _ Henv0).
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact Hfd.
    - exact Hms.
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SPa; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σa VSa). lia.
    - rewrite FRSa. lia.
    - lia.
    - lia.
    - exact HA. }
  intros [ga ra'] s' cf' (Σ4 & HC & FRS4 & CR4 & SP4 & VS4 & LV4 & LK4). cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ4 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa Hlra]] Hec2].
  cbn [fst snd] in Ee0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa, Hlra.
  destruct (Hera ga eq_refl Hmga) as (_ & _ & Eaina & _).
  split; [exact Hr|]. split; [exact Eaina|].
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GLK_AV; lia).
  rewrite gzw_wz in Ee0. subst e0.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  pose proof Hgfa as Hgfa0. destruct Hgfa as [[Hfa Hrela] Hoka].
  assert (INA2 : In (A, 248) (rt_live RT Σ4)) by (rewrite Hfa; inversion Hlive2; assumption).
  destruct Hrela as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & p1 & p2 &
                     Hh2 & Hzs2 & _).
  rewrite Eaina in Hzs2. unfold GZ_OFF_STRM in Hzs2.
  (* gz_look's frame: gz_avail left it (law_frame_above) *)
  assert (FR2 : rw_cells asegs m2 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -96)) ERRNO_IV yq Hfr2); [rewrite ESP1; lia| apply glA_out_errno; lia]. }
  (* gz_avail's return carries no model predicate: re-pin there *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ4 _ _ cf' HC')).
  { intros ms <-. eapply (glk_waft RT AF);
      [ exact HA0 | exact HA8 | exact HAh | exact ART2 | rewrite SP4, SPa; exact LOW | exact INA2 | exact FR2 | exact STK2
      | lia | exact USPH | exact LOS | exact HAlo | exact Hzs2 | exact Hr | exact MI2 ]. }
  intros c6 HA6. exists Σ4.
  destruct (asta_unpin RT Σ4 (fun _ => True) (cfg_model cf') _ c6 HA6) as [HA6' _].
  split; [| split; [rewrite FRS4; exact FRSa| split; [lia| split; [rewrite SP4; exact SPa| split; [rewrite VS4; exact VSa|
    split; [lia| exact (live_keep_trans _ _ _ _ _ _ _ LKa LK4)]]]]]].
  apply (asta_mono RT Σ4 (fun _ => True) _ _ c6 HA6'). intros ms (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 &
                                                               u3 & u4 & u5 & u6 & -> & STK6).
  destruct (stk_split asegs m2 lo (usp + -96) usp STK6 ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s' m2 (owned (Some ga)) sp (wz (usp + -96)) tp lo sE mE (owned (Some g)) Henv2a HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
    split; [split; [exact Henv6| split; [exact Htp2| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr (Z.le_refl _) (fun _ _ => I)) Fr2)|].
    split; [apply keeps_nil|].
    split; [| exact Hec2].
    unfold rd_pos. split; [| split; [exact (same_pos_trans g g1 ga Hpos1 Hposa)| exact Hlra]].
    unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite gzw_wz; reflexivity|].
    split; [exact Hr|]. split; [exact Hmga|]. split; [exact Hgfa0| split; [exact Hera| exact Hroka]].
  - cbn [ms_mem]. split; [exact ART2| split; [exact MI2| exact STK6]].
Qed.

(** The gz_avail call at a config at its entry (gz_look's frame pushed, the handle [g1] at [A]), and gz_look's
    return: the contract's post. *)
Lemma glA_avail2 : forall (Σa : rts RT) (PMa : Model -> Prop) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x9 x10 : word) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR (wz GLK_AV2) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz A)
                            a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 68)) (wz (A + 144)) (wz ((A + 64) ≫ 3 + SHB)) (wz SHB)
                            (wz ((A + 68) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) x9 x10 s11 t3 t4 t5 t6)
                         F (wz GZ_AVAIL_A) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σa m ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 ->
  same_pos g g1 -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - (crL - crA) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvA <= length (rt_live RT Σ) + lvL)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  implMA (gz_avail gops gfuel g1) s
    (fun z s' c' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ implMA (mret z) s' glA_Q c') cf.
Proof using HAlo HA8 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE HbN AVb Hres lv_of cr_of fk_of AF Hlaws client Hstk Hpca init2_stack cstack_of stack_of pc_of law_errno_cellA.
  intros Σa PMa g1 s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x9 x10 cf Hfd Hms HA FR Henv HART Hfr
         Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 Hcr1] & Hlv1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (AVb g1 A Hsz1) as AV. unfold call_contract_A in AV. rewrite Hpca in AV.
  eapply implMA_mono.
  { eapply AV.
    - exact Henv.
    - cbv beta. split; [split; [split; [exact Hgf| reflexivity]|]; split; [exact Hm1|]; split; [exact Her1| exact Hrok1]|].
      exact (glA_eca _ _ _ _ _ _ Henv0).
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact Hfd.
    - exact Hms.
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SPa; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σa VSa). lia.
    - rewrite FRSa. lia.
    - lia.
    - lia.
    - exact HA. }
  intros [ga ra'] s' cf' (Σ4 & HC & FRS4 & CR4 & SP4 & VS4 & LV4 & LK4). cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ4 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa Hlra]] Hec2].
  cbn [fst snd] in Ee0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa, Hlra.
  destruct (Hera ga eq_refl Hmga) as (_ & _ & Eaina & _).
  split; [exact Hr|]. split; [exact Eaina|].
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GLK_AV2; lia).
  rewrite gzw_wz in Ee0. subst e0.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  pose proof Hgfa as Hgfa0. destruct Hgfa as [[Hfa Hrela] Hoka].
  assert (INA2 : In (A, 248) (rt_live RT Σ4)) by (rewrite Hfa; inversion Hlive2; assumption).
  destruct Hrela as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & p1 & p2 &
                     Hh2 & Hzs2 & _).
  rewrite Eaina in Hzs2. unfold GZ_OFF_STRM in Hzs2.
  (* gz_look's frame: gz_avail left it (law_frame_above) *)
  assert (FR2 : rw_cells asegs m2 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -96)) ERRNO_IV yq Hfr2); [rewrite ESP1; lia| apply glA_out_errno; lia]. }
  (* gz_avail's return carries no model predicate: re-pin there *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ4 _ _ cf' HC')).
  { intros ms <-. eapply (glk_waft2 RT AF);
      [ exact HA0 | exact HA8 | exact HAh | exact ART2 | rewrite SP4, SPa; exact LOW | exact INA2 | exact FR2 | exact STK2
      | lia | exact USPH | exact LOS | exact HAlo | exact Hzs2 | exact Hr | exact MI2 ]. }
  intros c6 HA6. exists Σ4.
  destruct (asta_unpin RT Σ4 (fun _ => True) (cfg_model cf') _ c6 HA6) as [HA6' _].
  split; [| split; [rewrite FRS4; exact FRSa| split; [lia| split; [rewrite SP4; exact SPa| split; [rewrite VS4; exact VSa|
    split; [lia| exact (live_keep_trans _ _ _ _ _ _ _ LKa LK4)]]]]]].
  apply (asta_mono RT Σ4 (fun _ => True) _ _ c6 HA6'). intros ms (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 &
                                                               u3 & u4 & u5 & u6 & -> & STK6).
  destruct (stk_split asegs m2 lo (usp + -96) usp STK6 ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s' m2 (owned (Some ga)) sp (wz (usp + -96)) tp lo sE mE (owned (Some g)) Henv2a HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
    split; [split; [exact Henv6| split; [exact Htp2| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr (Z.le_refl _) (fun _ _ => I)) Fr2)|].
    split; [apply keeps_nil|].
    split; [| exact Hec2].
    unfold rd_pos. split; [| split; [exact (same_pos_trans g g1 ga Hpos1 Hposa)| exact Hlra]].
    unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite gzw_wz; reflexivity|].
    split; [exact Hr|]. split; [exact Hmga|]. split; [exact Hgfa0| split; [exact Hera| exact Hroka]].
  - cbn [ms_mem]. split; [exact ART2| split; [exact MI2| exact STK6]].
Qed.

(** gz_look's 'G' arm: the model after inflateReset's return. *)
Lemma glA_model_reset : forall (g0 : G) (i : IS) s (Q : G * Z -> St -> config -> Prop) cc,
  g_size g0 <> 0 -> g_direct g0 = -1 -> g_junk g0 = -1 -> s_z (g_strm g0) = ZInf i ->
  implMA (gret gops (gi_reset gops i)) s (fun i' s' cc' => implMA (mret (reset_of g0 i', 0)) s' Q cc') cc ->
  implMA (gz_look gops gfuel g0) s Q cc.
Proof.
  intros g0 i s Q cc Hnz Hd Hj Hz H. rewrite gret_mret in H. unfold gz_look.
  replace (g_size g0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). apply (gk_gret gops gret_mret nstep). cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  replace (g_direct g0 =? -1) with true by (symmetry; apply Z.eqb_eq; exact Hd). cbn [orb]. cbv beta iota.
  replace (g_junk g0 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite Hj; discriminate). cbn [andb].
  cbv beta iota.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). apply (gk_gret gops gret_mret nstep). cbv beta iota.
  rewrite Hz. rewrite gret_mret.
  pose proof (implMA_bindK nstep Hnobs (mret (gi_reset gops i)) (fun i' => mret (reset_of g0 i', 0)) s Q cc H) as H2.
  exact H2.
Qed.

(** inflateReset's call, from its entry: the handle is the model's reset one, then the return. *)
Lemma glA_rst : forall (Σa : rts RT) (PMa : Model -> Prop) (g1 : G) (i : IS) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x8 x9 x10 : word) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR (wz GLK_IR) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                            (wz (A + 136)) a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 68)) x4
                            (wz ((A + 64) ≫ 3 + SHB)) (wz SHB) (wz ((A + 68) ≫ 3 + SHB)) x8 x9 x10 s11 t3 t4 t5 t6)
                         F (wz INFLATERESET_A) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σa m ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 ->
  same_pos g g1 -> g_direct g1 = -1 -> g_junk g1 = -1 -> s_z (g_strm g1) = ZInf i -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - (crL - crA) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvA <= length (rt_live RT Σ) + lvL)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  implMA (gret gops (gi_reset gops i)) s (fun i' s' c' => implMA (mret (reset_of g1 i', 0)) s' glA_Q c') cf.
Proof using All.
  intros Σa PMa g1 i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x8 x9 x10 cf Hfd Hms HA FR Henv HART Hfr
         Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hd1 Hj1 Hz1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 Hcr1] & Hlv1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g1 eq_refl) as [Hgok [HA0' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain & _).
  rewrite Eain in Hzs.
  unfold gz_zstate in Hz. rewrite Hz1 in Hz. destruct Hz as (Hzr0 & Eti & Eto). subst ti to.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  pose (O := (g_self g1, GZ_STATE_SIZE) :: noz g1).
  assert (Eown : owned (Some g1) = O ++ iblocks i).
  { cbn [owned]. unfold gz_allocs, gz_owned, z_allocs, O, noz, msg_allocs. rewrite Hz1.
    replace (g_size g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz1).
    cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity. }
  destruct (noz_sep addr dblocks iblocks g1 Hsz1 Hdisj) as [Hnz Hzs_self].
  unfold z_allocs in Hnz, Hzs_self. rewrite Hz1 in Hnz, Hzs_self. rewrite <- Hfile in Hnz, Hzs_self.
  set (Kx := (A, A + GZ_OFF_STRM) :: fp_of addr (noz g1)).
  assert (Hdk : disj_all ((A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx).
  { unfold disj_all, Kx. constructor.
    - cbn [disjoint_from fst snd]. split; [unfold GZ_OFF_STRM; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact Hzs_self]. intros [x y] H. cbn [fst snd] in H |- *.
      unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. lia.
    - eapply Forall_impl; [|exact Hnz]. intros [x y] [H1 H2]. cbn [fst snd disjoint_from] in H1, H2 |- *.
      split; [unfold GZ_STATE_SIZE, ZSTREAM_SIZE, GZ_OFF_STRM in *; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact H2]. intros [x' y'] H. cbn [fst snd] in H |- *. lia. }
  assert (Hoi : owned_in addr (O ++ iblocks i) [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { constructor; [|constructor]. exists A, (A + GZ_STATE_SIZE).
    split; [| cbn [fst snd]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE, GZ_OFF_STRM; lia].
    unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity. }
  assert (Hkx : kx_off addr (O ++ iblocks i) (wz (usp + -96)) Kx).
  { apply kit_kx_owned. unfold Kx. constructor.
    - exists A, (A + GZ_STATE_SIZE). split; [| cbn [fst snd]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
      unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity.
    - apply Forall_forall. intros iv Hiv. exists (fst iv), (snd iv). split; [| lia].
      unfold O. cbn [app]. right. unfold fp_of in Hiv |- *. rewrite map_app. apply in_or_app. left. destruct iv; exact Hiv. }
  (* ireset_specA's new premise (the stream apart from the inflate blocks), from Hzs_self: every
     inflate block lies outside the gz_state chunk [A, A + 248), which holds the stream [A + 136, A + 248). *)
  assert (Hsepi : Forall (fun iv => A + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= A + GZ_OFF_STRM)
                    (fp_of addr (iblocks i))).
  { eapply Forall_impl; [| exact Hzs_self]. intros [x y] H. cbn [fst snd] in H |- *.
    unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_SIZE in *. lia. }
  pose proof (IRESETA O (A + GZ_OFF_STRM) ni 0 no ao i p1 p2 Kx Hdk Hoi Hsepi ltac:(unfold GZ_OFF_STRM; lia)
                ltac:(unfold GZ_OFF_STRM; clear - HA8; Z.div_mod_to_equations; lia)) as IC.
  unfold call_contract_A in IC.
  eapply implMA_mono.
  { eapply IC.
    - rewrite <- Eown. exact Henv.
    - cbv beta. split; [exact Hzs|]. split; [exact Hzr0|]. split; [unfold GZ_OFF_STRM; reflexivity| exact Hkx].
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact Hfd.
    - exact Hms.
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SPa; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σa VSa). lia.
    - rewrite FRSa. lia.
    - lia.
    - lia.
    - exact HA. }
  intros i' s' cf' (Σ4 & HC & FRS4 & CR4 & SP4 & VS4 & LV4 & LK4). cbv beta.
  destruct (ASTA_unpack RT Σ4 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (Ec0 & Hib & [p1' [p2' Hzs2]] & Hzri2).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GLK_IR; lia).
  cbv beta in Henv2. rewrite <- Eown in Henv2.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  assert (INA2 : In (A, 248) (rt_live RT Σ4)) by (rewrite Hfile; inversion Hlive2; assumption).
  assert (FR2 : rw_cells asegs m2 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -96)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells asegs m2 A
             (gz_head (x_have (g_x g1)) nxt (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1)))
                (g_size g1) (g_want g1) inp outp (g_direct g1) how start eof past (g_level g1) (g_strategy g1) rst skip
                (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 pad0) pad1)).
  { apply (rw_cells_keeps Kx m m2 A _ A (A + 136) Hk2); [left; reflexivity| lia| rewrite gz_head_size; lia| exact Hhead]. }
  pose proof (glk_hd_ofA g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 GH2) as GG2.
  rewrite Hd1, Hj1 in GG2.
  assert (Hzs2' : rw_cells asegs m2 (A + 136) (zs_head ni 0 (i_tin i') no ao (i_tout i') p1' p2')).
  { unfold GZ_OFF_STRM in Hzs2. exact Hzs2. }
  assert (Hzs2'' : rw_cells asegs m2 (A + 136) (zs_head ni 0 (i_tin i') no ao (i_tout i') p1' p2')) by exact Hzs2'.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ4 _ _ cf' HC')).
  { intros ms <-. eapply (glk_wrst RT AF);
      [ exact HA0 | exact HA8 | exact HAh | exact ART2 | rewrite SP4, SPa; exact LOW | exact INA2 | exact FR2
      | exact STK2 | lia | exact USPH | exact LOS | exact HAlo | exact GG2 | exact Hzs2'' | exact MI2 ]. }
  intros c6 HA6. exists Σ4.
  destruct (asta_unpin RT Σ4 (fun _ => True) (cfg_model cf') _ c6 HA6) as [HA6' _].
  rewrite Eown in LKa.
  split; [| split; [rewrite FRS4; exact FRSa| split; [lia| split; [rewrite SP4; exact SPa| split; [rewrite VS4; exact VSa|
    split; [lia| cbn [fst]; rewrite (own_reset dblocks iblocks g1 i i' Hz1 Hib), Eown;
                 exact (live_keep_trans _ _ _ _ _ _ _ LKa LK4)]]]]]].
  apply (asta_mono RT Σ4 (fun _ => True) _ _ c6 HA6').
  intros ms (m3 & u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & -> & STK6 & GH3 & ZP3 & MU3 &
             WM3 & MI3).
  assert (HinA : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some g1)))).
  { rewrite Eown. unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity. }
  assert (HW : forall x, outside (fp_of addr (owned (Some g1))) x -> outside [(A, A + 136)] x).
  { intros x Hx. cbn [outside]. split; [|exact I]. pose proof (outside_in _ _ _ _ Hx HinA). unfold GZ_STATE_SIZE in *. lia. }
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (owned (Some g1))) m2 m3).
  { eapply munch_weaken; [| exact MU3]. intros x Hx. apply HW. destruct Hx as [_ Hx]. exact Hx. }
  destruct (Lown c s' m2 m3 (owned (Some g1)) (wz (usp + -96)) tp lo Henv2a MUo WM3 MI3) as [Henv3 Hfr3].
  destruct (stk_split asegs m3 lo (usp + -96) usp STK6 ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s' m3 (owned (Some g1)) sp (wz (usp + -96)) tp lo sE mE (owned (Some g)) Henv3 HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) [] ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr2.
  pose proof (Lmono c s' s' m2 m3 sp (wz (usp + -96)) [] ERRNO_IV Hfr3 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr3.
  assert (Hmem2 : gz_mem asegs addr dblocks iblocks m2 g1 inp outp ni).
  { eapply gz_mem_keeps_noz; [exact Hfields| exact Hmem| exact Hsz1| | exact Hk2|].
    - intros Ha. exfalso. exact (Ha Eain).
    - intros iv Hiv. unfold Kx. right. exact Hiv. }
  set (g' := reset_of g1 i').
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
    split; [cbn [fst]; rewrite (own_reset dblocks iblocks g1 i i' Hz1 Hib);
            split; [exact Henv6| split; [exact Htp2| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _
                     (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr (Z.le_refl _) (fun _ _ => I)) Fr2) Fr3)|].
    split; [apply keeps_nil|].
    split; [| exact (glA_eca _ _ _ _ _ _ Henv6)].
    unfold rd_pos, rd_res, rd_after. cbn [fst snd].
    split; [|split].
    2: { exact Hpos1. }
    2: { unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz1| intros E; discriminate E]. }
    split; [rewrite gzw_wz; reflexivity|].
    split; [left; reflexivity|]. split; [exact Hm1|].
    split; [|split].
    2: { exact (er_reset g1 i' Her1 Hm1 Hsz1 Hj1). }
    2: { intros g0 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok1 g1 eq_refl Hm1)). }
    split; [split; [exact Hfile|]|].
    2: { intros g0 E. injection E as <-. exact (conj (ok_reset g1 i' Hgok Hm1) (conj HA0' HA63)). }
    rewrite Hfile.
    eapply (rel_hd addr dblocks iblocks zrd zri d_tin d_tout i_tin i_tout zrd_frame zri_frame m2 m3 g1 g' nxt inp outp
              start skip ni no (i_tin i') (i_tout i') GZIP eof past rst ao pad0 pad1 p1' p2');
      [exact Hfields| exact Hmem2| | exact Hdisj| exact Hrng| | exact WM3| | | | | reflexivity| reflexivity| reflexivity
      | reflexivity| reflexivity| | reflexivity| exact Hm1| exact Hm1].
    + unfold gz_zstate, g', reset_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z].
      rewrite <- Hfile. exact (conj Hzri2 (conj eq_refl eq_refl)).
    + eapply munch_weaken; [|exact MU3]. intros x Hx. unfold hz_iv in Hx. rewrite <- Hfile in Hx.
      cbn [outside] in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I].
    + rewrite <- Hfile. apply (glk_hd_toA g'); [exact Hm1| exact L16|].
      replace (g_junk g') with 0 by (unfold g', reset_of; cbn [set_direct set_junk g_junk]; rewrite Hj1; reflexivity).
      exact GH3.
    + rewrite <- Hfile. change (s_ain (g_strm g')) with (s_ain (g_strm g1)). rewrite Eain.
      eapply rw_cells_transport; [exact Hzs2| exact MU3| exact WM3|].
      rewrite zs_head_size. cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
    + exact (fields_reset addr g1 i' inp outp nxt start skip ni no how eof past rst ao Hfields Hm1).
    + right. split; reflexivity.
    + unfold z_allocs, g', reset_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z]. rewrite Hz1. exact Hib.
  - cbn [ms_mem]. split; [| split; [exact MI3| exact STK6]].
    apply (ART_of_munch RT AF Σ4 m2 m3 _ lo ART2 ltac:(rewrite SP4, SPa; exact LOW) MU3 WM3).
    apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact INA2| lia].
Qed.

(** The direct / junk test, at its entry: the three arms. *)
Lemma glA_tst : forall (Σa : rts RT) (PMa : Model -> Prop) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 ra' : word) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
                            x2 x3 x4 x5 (wz SHB) x7 x8 x9 x10 s11 t3 t4 t5 t6)
                         F (wz GLK_TST) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σa m ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 ->
  same_pos g g1 -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - (crL - crA) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvA <= length (rt_live RT Σ) + lvL)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  implMA (gz_look gops gfuel g1) s glA_Q cf.
Proof using All.
  intros Σa PMa g1 s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 ra' cf Hfd Hms HA FR Henv
         HART Hfr Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  destruct (Her1 g1 eq_refl Hm1) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok &
                                     Hob & Hjk & Hbuf).
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eain in Hzs. unfold GZ_OFF_STRM in Hzs.
  pose proof (glk_hd_ofA g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hhead) as GH.
  assert (INA : In (A, 248) (rt_live RT Σa)) by (rewrite Hfile; inversion Hlive; assumption).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σa PMa _ cf HA) as HAp. fold mo0 in HAp.
  destruct Hjk as [Ej|Ej].
  - destruct (Z.eq_dec (g_direct g1) (-1)) as [Ed|Ed].
    + destruct (Hz1 Hsz1) as [i Ei].
      apply (glA_model_reset g1 i s glA_Q cf Hsz1 Ed Ej Ei).
      rewrite Ed, Ej in GH.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σa PMa mo0 _ _ cf Hms HAp).
      { intros ms <-. eapply (glk_tst_reset RT AF);
          [ exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact GH | exact Hzs | exact MI ]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σa _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & ->) & HA1).
      clear HA1x.
      eapply glA_rst; [exact (pin_fdfs_only PMa mo0 Hfd)| exact (pin_mat_stable PMa mo0 Hms)| exact HA1| exact FR| exact Henv|
                       exact HART| exact Hfr| exact Hgf0| exact Hm1| exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Ed|
                       exact Ej| exact Ei| exact Hfc| exact FRSa| exact SPa| exact VSa| exact CRa| exact LVa| exact LKa].
    + apply (gk_model_nz gops gret_mret gbind_mbind gfuel nstep Hnobs); [exact Hsz1| exact Ed| rewrite Ej; lia|].
      rewrite Ej in GH.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σa PMa mo0 _ _ cf Hms HAp).
      { intros ms <-. eapply (glk_tst_avail RT AF);
          [ exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact GH | exact Hzs
          | destruct Edir as [E|[E|E]]; [exfalso; exact (Ed E)| left; exact E| right; exact E] | exact MI ]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σa _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & ->) & HA1).
      clear HA1x.
      eapply glA_avail; [exact (pin_fdfs_only PMa mo0 Hfd)| exact (pin_mat_stable PMa mo0 Hms)| exact HA1| exact FR| exact Henv|
                         exact HART| exact Hfr| exact Hgf0| exact Hm1| exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Hfc|
                         exact FRSa| exact SPa| exact VSa| exact CRa| exact LVa| exact LKa].
  - apply (gk_model_avail2 gops gret_mret gbind_mbind gfuel nstep Hnobs); [exact Hsz1| exact Ej| exact Eain|].
    rewrite Ej in GH.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σa PMa mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply (glk_tst_avail2 RT AF);
        [ exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact GH | exact Hzs | exact Edir | exact MI ]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σa _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & ->) & HA1).
    clear HA1x.
    eapply glA_avail2; [exact (pin_fdfs_only PMa mo0 Hfd)| exact (pin_mat_stable PMa mo0 Hms)| exact HA1| exact FR| exact Henv|
                        exact HART| exact Hfr| exact Hgf0| exact Hm1| exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Hfc|
                        exact FRSa| exact SPa| exact VSa| exact CRa| exact LVa| exact LKa].
Qed.

(** The buffers exist: the frame push, gz_avail, the return. *)
Lemma glA_nz : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc -> g_size g <> 0 ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GLK mE)) cf ->
  implMA (gz_look gops gfuel g) sE glA_Q cf.
Proof using All.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hnz HA.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HcallE as (ST0 & _ & _ & _ & _).
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI.
  pose proof (Lssep _ _ _ _ _ _ _ HenvE0) as Hssep.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof HgfE as Hgf0. pose proof HgfE as Hgf1. destruct Hgf1 as [[_ Hrel] Hok].
  destruct (Hok g eq_refl) as [Hgok _].
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eain in Hzs. unfold GZ_OFF_STRM in Hzs.
  assert (INA : In (A, 248) (rt_live RT Σ)) by (inversion HliveE; assumption).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. eapply (glk_wnz RT AF);
      [ exact HA0 | exact HA8 | exact HAh | exact HartE | exact LOW | exact INA | exact ST0 | lia | exact USPH | exact LOS
      | exact HAlo | exact (af_client_consts RT AF Σ mE HartE) | exact Hhead | exact Hzs | exact Hnz
      | lia | exact MI ]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & (m1 & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' &
                                                    t4' & t5' & t6' & -> & FR1 & STK1 & GH1 & ZP1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (Henv1 : envA Σ c sE m1 (owned (Some g)) (wz (usp + -96)) tp lo).
  { split; [| split; [exact HtpE| split; [exact HliveE| split; [exact HclE| split; [exact HcfE| exact HbdE]]]]].
    apply (Lpush c sE mE m1 (owned (Some g)) sp (wz (usp + -96)) tp lo HenvE0); [rewrite ESP1; lia| | exact WM1| exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) mE m1).
  { apply (disj_all_keeps asegs _ _ mE m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri sE sE mE m1 _ g HgfE
                (proj1 (pf_api_read g Her Hmode g eq_refl)) KEEP) as Hgf1.
  pose proof (Lloc c sE mE m1 sp [] (usp - 96) MU1 WM1 ltac:(do 3 eexists; split; [exact HenvE0| lia])) as Fr1.
  eapply glA_tst; [exact (pin_fdfs_only PMc mo0 Hfd)| exact (pin_mat_stable PMc mo0 Hms)| exact HA1| exact FR1|
                     exact Henv1| exact ART1| exact Fr1| exact Hgf1| exact Hmode| exact Her| exact Hrok| exact Hnz|
                     exact (same_pos_refl g)| exact Hfc| reflexivity| reflexivity| reflexivity| | | exact (live_keep_refl _ _ _)].
  - pose proof HbN as ([Hcr0 Hcr1] & _). lia.
  - pose proof HbN as (_ & Hlv1). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* size = 0: what the handle is at the entry                                 *)
(* ------------------------------------------------------------------------- *)

Section Z.
Variables (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 jz : list byte).
Local Notation hd size inp' outp' :=
  (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) size (g_want g) inp' outp'
           (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
           (pad0_14 g pad0) pad1).
Hypothesis Hhead : rw_cells asegs mE A (hd 0 inp outp).
Hypothesis Hzs : rw_cells asegs mE (A + 136) (zs_head ni 0 ti no ao to p1 p2).
Hypothesis Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao.
Hypothesis Hpath : u8arr asegs mE (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Hypothesis Hmsg : forall p bs, g_msg g = Some (p, bs) -> u8arr asegs mE (addr p) (gz_bytes (bs ++ [0])).
Hypothesis Hzz : rw_cells asegs mE (A + 184) [CB 64 jz].
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).
Hypothesis Hsz0 : g_size g = 0.
(** The two mallocs and inflateInit2_'s on top of gz_avail's budget. *)
Hypothesis HbZ : 2 * 134217728 + mcost GIA_STATE_SIZE + crA <= crL /\ (3 + lvA <= lvL)%nat.

Lemma glA_zparts : s_ain (g_strm g) = 0 /\ 0 < g_want g < 2 ^ 30 /\ s_z (g_strm g) = ZNone /\ g_want g <= 32256
                   /\ gz_ok g.
Proof using Hsz0 Her Hmode HgfE mE sE iblocks dblocks i_tout i_tin d_tout d_tin zri zrd addr St.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof HgfE as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _].
  exact (conj Eain (conj Hwant (conj (Hz0 Hsz0) (conj (glA_want g Hgok) Hgok)))).
Qed.

Lemma glA_owned_len : (length (owned (Some g)) <= 3)%nat.
Proof using HbZ Hsz0 Hmsg Her Hmode HgfE HfkE HbN lvL lvA crL crA Σ mE sE Hres lv_of cr_of fk_of RT i_tout i_tin d_tout d_tin zri zrd addr St.
  destruct glA_zparts as (_ & _ & Ez & _).
  unfold GzContracts.owned, gz_allocs, gz_owned, z_allocs. rewrite Hsz0, Ez.
  destruct (g_msg g) as [[p bs]|]; cbn; lia.
Qed.

(** What the handle owns besides its block lies below the stack and outside the block. *)
Lemma glA_owned_out : Forall (fun iv => snd iv <= lo /\ (A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A))
                             (fp_of addr (gz_owned dblocks iblocks g)).
Proof using HbZ Hdisj HfkE HenvE HbN lvL lvA crL crA Σ mE sE c tp sp Hheap Hres lv_of cr_of fk_of RT cl_frames cl_live env Cl St.
  pose proof Hdisj as H. change (gz_fp addr dblocks iblocks g)
    with ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)) in H.
  cbn [ivs_disjoint fst snd] in H. destruct H as [H _].
  pose proof HenvE as (HenvE0 & _).
  pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as Hb.
  change (Forall (fun iv => snd iv <= lo) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in Hb.
  inversion Hb as [|? ? _ Hb']; subst. rewrite Forall_forall in H, Hb' |- *. intros iv Hiv.
  pose proof (H iv Hiv). pose proof (Hb' iv Hiv). cbv beta in *. lia.
Qed.

(** The path and the message, unchanged. *)
Definition glA_pm (m : mem) : Prop :=
  u8arr asegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr asegs m (addr p) (gz_bytes (bs ++ [0]))).

Lemma glA_pm_gen : forall (P : mem -> mem -> Z -> Z -> Prop) m m',
  (forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) -> n = Z.of_nat (length bs) ->
     P m m' (addr p) n -> u8arr asegs m (addr p) bs -> u8arr asegs m' (addr p) bs) ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> P m m' (fst iv) (snd iv - fst iv)) ->
  glA_pm m -> glA_pm m'.
Proof using HbZ HfkE HbN lvL lvA crL crA Σ Hres lv_of cr_of fk_of RT.
  intros P m m' T HP [Hp Hm]. split.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1)).
    + apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
    + unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    + pose proof (HP _ (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1) (in_owned_path dblocks iblocks g))) as H.
      cbn [fst snd] in H. replace (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1) - addr (fst (g_path g)))
        with (zlen (snd (g_path g)) + 1) in H by lia. exact H.
    + exact Hp.
  - intros p bs E. apply (T p (zlen bs + 1)).
    + apply (in_fp addr _ (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs E).
    + unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    + pose proof (HP _ (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E))) as H.
      cbn [fst snd] in H. replace (addr p + (zlen bs + 1) - addr p) with (zlen bs + 1) in H by lia. exact H.
    + exact (Hm p bs E).
Qed.

Lemma glA_pm_munch : forall m m' W, glA_pm m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) -> glA_pm m'.
Proof using HbZ HfkE HbN lvL lvA crL crA Σ Hres lv_of cr_of fk_of RT.
  intros m m' W H MU WM HW. rewrite Forall_forall in HW.
  apply (glA_pm_gen (fun _ _ a n => disjoint_from W a n) m m'); [| exact HW| exact H].
  intros p n bs _ En D Hu. apply (gk_u8_munch W m m' (addr p) bs Hu MU WM). rewrite <- En. exact D.
Qed.

Lemma glA_pm_keeps : forall m m' K, glA_pm m -> keeps asegs K m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv K) -> glA_pm m'.
Proof using HbZ HfkE HbN lvL lvA crL crA Σ Hres lv_of cr_of fk_of RT.
  intros m m' K H HK HKi.
  apply (glA_pm_gen (fun _ _ a n => In (a, a + n) K) m m'); [| | exact H].
  - intros p n bs _ En Hin Hu. exact (u8arr_keeps K m m' (addr p) n bs HK Hin ltac:(lia) Hu).
  - intros [x y] Hiv. cbn [fst snd]. replace (x + (y - x)) with y by lia. exact (HKi _ Hiv).
Qed.

Lemma glA_pm_pres : forall (live : list (Z * Z)) (frames : list (Z * nat)) sp' d n m m', glA_pm m ->
  rt_pres_ex live frames sp' d n m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) ->
     forall x, fst iv <= x < snd iv -> aclient live frames sp' x /\ ~ (d <= x < d + n)) ->
  glA_pm m'.
Proof using HbZ HfkE HbN lvL lvA crL crA Σ Hres lv_of cr_of fk_of RT.
  intros live frames sp' d n m m' H HP HX.
  apply (glA_pm_gen (fun _ _ a k => forall x, a <= x < a + k -> aclient live frames sp' x /\ ~ (d <= x < d + n)) m m');
    [| | exact H].
  - intros p k bs _ Ek HXk Hu. apply (gk_pres_u8 live frames sp' d n m m' (addr p) bs HP); [| exact Hu].
    intros x Hx. apply HXk. lia.
  - intros [x y] Hiv z Hz. cbn [fst snd] in Hz. apply (HX _ Hiv). cbn [fst snd]. lia.
Qed.

(** The allocations along the way: the entry's, then [in], then [out]. *)
Definition glA_O1 (pi : ptr) : list (ptr * Z) := (pi, g_want g) :: owned (Some g).
Definition glA_O2 (pi po : ptr) : list (ptr * Z) := (po, g_want g * 2) :: glA_O1 pi.

Lemma glA_in_O1 : forall pi iv, In iv (fp_of addr (owned (Some g))) -> In iv (fp_of addr (glA_O1 pi)).
Proof using. intros pi iv H. unfold glA_O1, fp_of in *. cbn [map In]. right. exact H. Qed.
Lemma glA_in_O2 : forall pi po iv, In iv (fp_of addr (owned (Some g))) -> In iv (fp_of addr (glA_O2 pi po)).
Proof using. intros pi po iv H. unfold glA_O2. unfold fp_of at 1. cbn [map In]. right. apply glA_in_O1. exact H. Qed.
Lemma glA_self_owned : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some g))).
Proof using. exact (in_gzfp_self addr dblocks iblocks g). Qed.
Lemma glA_gzo_owned : forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv (fp_of addr (owned (Some g))).
Proof using. intros iv H. exact (in_gzfp_owned addr dblocks iblocks g iv H). Qed.

(** gz_avail on the handle gz_look built, from inflateInit2_'s return. *)
Lemma glA_z3 : forall (Σ3 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (i : IS)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x8 x9 x10 : word) (p1' p2' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GLK_II) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                                      (wz 0) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB) (wz ((A + 40) ≫ 3 + SHB))
                                      x8 x9 x10 s11 t3 t4 t5 t6)
                                   F (wz GLK_II) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σ3 c s m (glA_O2 pi po ++ iblocks i) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells asegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells asegs m (A + 136) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + 136) i -> i_tin i = 0 -> i_tout i = 0 ->
  glA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (glA_O2 pi po ++ iblocks i)) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (glA_O2 pi po ++ iblocks i)) ->
  frm0 fc ->
  rt_frames RT Σ3 = rt_frames RT Σ -> rt_sp0 RT Σ3 = rt_sp0 RT Σ -> rt_vsh RT Σ3 = rt_vsh RT Σ ->
  rt_credit RT Σ - (2 * 134217728 + mcost GIA_STATE_SIZE) <= rt_credit RT Σ3 ->
  (length (rt_live RT Σ3) <= length (rt_live RT Σ) + 3)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ3) (owned (Some g)) (glA_O2 pi po ++ iblocks i) ->
  implMA (gz_look gops gfuel (set_z (ZInf i) (gk_gb g pi po (map (fun b => bv_unsigned b) bsi)
                                                           (map (fun b => bv_unsigned b) bso)))) s glA_Q cf.
Proof using All.
  intros Σ3 PMb mob pi po bsi bso i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x8 x9 x10 p1' p2' cf
         Hfd Hms Hli Hlo HA FR Henv HART Hfr Hrd GH ZS Hz Hti Hto PM Bi Bo Hd Hr Hfc FRS3 SP3 VS3 CR3 LV3 LK3.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof glA_zparts as (Eain & Hwant & Ezn & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  set (usp := bv_unsigned sp) in *.
  set (g1 := set_z (ZInf i) (gk_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
  assert (Hli' : zlen (map (fun b => bv_unsigned b) bsi) = g_want g) by (unfold zlen; rewrite length_map; exact Hli).
  assert (Hlo' : zlen (map (fun b => bv_unsigned b) bso) = g_want g * 2) by (unfold zlen; rewrite length_map; exact Hlo).
  pose proof (gk_perm_g1 dblocks iblocks g pi po _ _ i Hsz0 Ezn ltac:(lia) Hli' Hlo') as P1.
  fold g1 in P1.
  assert (Henv1 : envA Σ3 c s m (owned (Some g1)) (wz (usp + -96)) tp lo).
  { split; [exact (Lperm _ _ _ _ _ _ _ _ P1 Henv0)|]. split; [exact Htp|].
    split; [exact (gk_forall_perm _ _ _ P1 Hlive)| split; [exact Hcl| split; [exact Hcf| rewrite <- (Permutation_length P1); exact Hbd]]]. }
  pose proof (Permutation_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) P1) as P2.
  assert (Hd1 : ivs_disjoint (gz_fp addr dblocks iblocks g1)) by exact (gk_disj_perm _ _ P2 Hd).
  assert (Hr1 : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g1))
    by exact (gk_forall_perm _ _ _ P2 Hr).
  assert (Hrel1 : gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g1).
  { exact (gk_gen_rel_g1 addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks g pi po bsi bso i m A nxt inp outp start
             skip ni no how eof past rst ao pad0 pad1 p1' p2' Hsz0 Hmode Hhave Hfields Hli Hlo GH ZS Hz Hti Hto
             (proj1 PM) (proj2 PM) ltac:(destruct Bi as [Hb Hw]; split; [rewrite <- Hli; exact Hw| exact Hb])
             ltac:(destruct Bo as [Hb Hw]; split; [rewrite <- Hlo; exact Hw| exact Hb]) Hd1 Hr1). }
  assert (Hgf1 : gzh s m A (Some g1)).
  { split; [split; [exact (f_equal addr (eq_sym (gk_g1_self g pi po _ _ i)))| exact Hrel1]|]. intros g' E. injection E as <-.
    idtac.
    exact (conj (gk_gen_ok_g1 g pi po _ _ i Hgok Hsz0 Hmode Hwant Hli' Hlo') (conj HA0' HA63)). }
  assert (INA : In (A, 248) (rt_live RT Σ3)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)).
    unfold glA_O2, glA_O1. apply in_or_app. left. right. right. left. reflexivity. }
  (* inflateInit2_ returned Z_OK: back to the avail check, to gz_avail(state) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 PMb mob _ _ cf Hms HA).
  { intros ms <-. exact (glk_wz5 A (usp + -96) (wz GLK_II) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB)
                           (wz ((A + 40) ≫ 3 + SHB)) x8 x9 x10 s11 t3 t4 t5 t6 F fc m (Lmi _ _ _ _ _ _ _ Henv0)). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ3 _ _ c1 HA1x) as (ms1 & -> & HA1).
  clear HA1x.
  pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 _] & _).
  pose proof HbZ as (Hcr1 & Hlv1). rewrite glA_mc_state in Hcr1, CR3.
  eapply glA_tst; [exact (pin_fdfs_only PMb mob Hfd)| exact (pin_mat_stable PMb mob Hms)| exact HA1| exact FR|
                     exact Henv1| exact HART| exact Hfr| exact Hgf1| unfold g1; rewrite gk_g1_mode; exact Hmode|
                     exact (gk_gen_er_g1 g pi po _ _ i (gk_bytes_range bso) Her Hmode Hhave)| | | | exact Hfc|
                     exact FRS3| exact SP3| exact VS3| lia| lia| exact (live_keep_perm_r _ _ _ _ _ _ P1 LK3)].
  - intros g' E _. injection E as <-. unfold g1. rewrite gk_g1_fd. exact Hrd.
  - unfold g1. rewrite gk_g1_size. lia.
  - exact (gk_same_pos_g1 g pi po _ _ i).
Qed.

Lemma glA_z2 : forall (Σ2 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x8 x9 x10 : word) (zm zst : word) (zr : list byte)
    (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  ASTA RT Σ2 (pin PMb mob) (eq (MS (mkR (wz GLK_MS) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                                      a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB) (wz ((A + 40) ≫ 3 + SHB))
                                      x8 x9 x10 s11 t3 t4 t5 t6)
                                   F (wz GLK_MS) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σ2 c s m (glA_O2 pi po) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ2 m ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells asegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells asegs m (A + 136) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr] ->
  glA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (glA_O2 pi po)) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (glA_O2 pi po)) ->
  frm0 fc ->
  rt_frames RT Σ2 = rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - 2 * 134217728 <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + 2)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g)) (glA_O2 pi po) ->
  implMA (gi_init2 gops) s
    (fun ri s5 c5 =>
       match ri with
       | inl is =>
           implMA (gz_look gops gfuel (set_z (ZInf is) (gk_gb g pi po (map (fun b => bv_unsigned b) bsi)
                                                                     (map (fun b => bv_unsigned b) bso)))) s5 glA_Q c5
       | inr _ => False
       end) cf.
Proof using All.
  intros Σ2 PMb mob pi po bsi bso s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x8 x9 x10 zm zst zr
         cf Hfd Hms Hli Hlo HA FR Henv HART Hfr Hrd GH ZS ZQ PM Bi Bo Hd Hr Hfc FRS2 SP2 VS2 CR2 LV2 LK2.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof glA_zparts as (Eain & Hwant & Ezn & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 _] & _).
  pose proof HbZ as (Hcr1 & Hlv1).
  rewrite glA_mc_state in Hcr1.
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof glA_owned_out as Hout.
  (* to inflateInit2_(strm, 31, "1.3.1", 112) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 PMb mob _ _ cf Hms HA).
  { intros ms <-. exact (glk_wz4 A (usp + -96) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB)
                           (wz ((A + 40) ≫ 3 + SHB)) x8 x9 x10 s11 t3 t4 t5 t6 F fc m MI). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ2 _ _ c1 HA1x) as (ms1 & (u4 & u5 & u6 & u7 & ->) & HA1). clear HA1x.
  (* inflateInit2_: it keeps the head, the buffers and what the handle owns *)
  set (Kx := (A, A + 136) :: fp_of addr ((po, g_want g * 2) :: (pi, g_want g) :: gz_owned dblocks iblocks g)).
  assert (Dpo : addr po + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr po).
  { unfold glA_O2, glA_O1 in Hd. unfold fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
    destruct Hd as [Hd1 _]. rewrite Forall_forall in Hd1. pose proof (Hd1 _ (glA_in_O1 pi _ glA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (Dpi : addr pi + g_want g <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { unfold glA_O2, glA_O1 in Hd. unfold fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
    destruct Hd as [_ [Hd2 _]]. rewrite Forall_forall in Hd2. pose proof (Hd2 _ glA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (HKx : disj_all [(A + 136, A + 136 + ZSTREAM_SIZE)] Kx).
  { unfold disj_all, Kx. apply Forall_cons; [cbn [fst snd disjoint_from]; split; [left; lia| exact I]|].
    unfold fp_of at 1. cbn [map].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *; split; [lia| exact I]|].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *; split; [lia| exact I]|].
    eapply Forall_impl; [|exact Hout]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *. split; [lia| exact I]. }
  assert (HOS : owned_in addr (glA_O2 pi po) [(A + 136, A + 136 + ZSTREAM_SIZE)]).
  { apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
    split; [exact (glA_in_O2 pi po _ glA_self_owned)|]. cbn [fst snd]. unfold ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  assert (HKO : forall sp', kx_off addr (glA_O2 pi po) sp' Kx).
  { intros sp'. unfold kx_off, Kx. apply Forall_cons.
    - left. apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
      split; [exact (glA_in_O2 pi po _ glA_self_owned)|]. cbn [fst snd]. unfold GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros [x y] Hxy. left. apply Forall_cons; [| apply Forall_nil]. exists x, y.
      split; [| cbn [fst snd]; lia].
      unfold glA_O2, glA_O1. unfold fp_of in Hxy |- *. cbn [map In fst snd] in Hxy |- *.
      destruct Hxy as [E|[E|Hxy]]; [left; exact E| right; left; exact E| right; right].
      apply (glA_gzo_owned (x, y)). exact Hxy. }
  pose proof (INIT2A (glA_O2 pi po) (A + 136) 0 0 ti no ao to p1 p2 zm zst zr Kx HKx HOS ltac:(lia)
                ltac:(clear - HA8; Z.div_mod_to_equations; lia)
                ltac:(unfold glA_O2, glA_O1; cbn [length]; pose proof glA_owned_len; lia)) as IC.
  assert (ZP1 : rw_cells asegs m (A + 136)
                  (zs_head 0 0 ti no ao to p1 p2 ++ [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr])).
  { apply gk_rw_cells_app; [exact ZS|]. rewrite zs_head_size. unfold ZSTREAM_PUB.
    replace (A + 136 + Z.of_nat (Z.to_nat 48)) with (A + 184) by lia. exact ZQ. }
  unfold call_contract_A in IC.
  eapply implMA_mono.
  { eapply IC.
  - exact Henv.
  - cbv beta. split; [exact ZP1|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity| exact (HKO _)].
  - constructor.
  - rewrite ESP1. lia.
  - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
  - exact Hfc.
  - exact (pin_fdfs_only PMb mob Hfd).
  - exact (pin_mat_stable PMb mob Hms).
  - exact HART.
  - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP2; exact LOW|]. split; [lia|].
    split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
  - rewrite ESP1, (rt_ceil_vsh RT Σ Σ2 VS2). lia.
  - rewrite FRS2. lia.
  - rewrite glA_mc_state. lia.
  - lia.
  - exact HA1. }
  - intros ri s' cf' (Σ3 & HC & FRS3 & CR3 & SP3 & VS3 & LV3 & LK3).
    destruct (ASTA_unpack RT Σ3 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
    unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
    destruct Hres2 as (i & -> & Ee0 & Hti & Hto & (p1' & p2' & ZS2) & Hz2 & Hdi & Hri & Hxi).
    cbv iota.
    cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
    rewrite ret_pc_even in HC' by (unfold GLK_II; lia).
    rewrite gzw_wz in Ee0. unfold Z_OK in Ee0. subst e0.
    (* what the caller knew, across inflateInit2_ *)
    assert (FR2 : rw_cells asegs m2 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
    { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
      apply (Labove c s s' m m2 (wz (usp + -96)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
    assert (GH2 : rw_cells asegs m2 A (hd (g_want g) (addr pi) (addr po))).
    { apply (rw_cells_keeps Kx m m2 A _ A (A + 136) Hk2); [left; reflexivity| lia| rewrite gz_head_size; lia| exact GH]. }
    assert (PM2 : glA_pm m2).
    { apply (glA_pm_keeps m m2 Kx PM Hk2). intros iv Hiv. unfold Kx. right.
      unfold fp_of at 1. cbn [map In]. right. right. exact Hiv. }
    assert (Bi2 : u8arr asegs m2 (addr pi) bsi).
    { apply (u8arr_keeps Kx m m2 (addr pi) (g_want g) bsi Hk2); [| lia| exact Bi].
      unfold Kx. right. unfold fp_of. cbn [map In fst snd]. right. left. reflexivity. }
    assert (Bo2 : u8arr asegs m2 (addr po) bso).
    { apply (u8arr_keeps Kx m m2 (addr po) (g_want g * 2) bso Hk2); [| lia| exact Bo].
      unfold Kx. right. unfold fp_of. cbn [map In fst snd]. left. reflexivity. }
    pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
    eapply (glA_z3 Σ3 (fun _ => True) (cfg_model cf') pi po bsi bso i s' m2 F2 fc2);
      [ exact fdfs_only_true | exact mat_stable_true | exact Hli | exact Hlo | exact (asta_pin RT Σ3 _ _ cf' HC')
      | exact FR2 | exact Henv2 | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2)
      | exact (rd_frame c s s' m m2 _ [] (g_fd g) Hfr2 Hrd) | exact GH2 | exact ZS2 | exact Hz2 | exact Hti
      | exact Hto | exact PM2 | exact Bi2 | exact Bo2 | | | exact Hfc2 | rewrite FRS3; exact FRS2
      | rewrite SP3; exact SP2 | rewrite VS3; exact VS2 | rewrite glA_mc_state in CR3 |- *; lia | lia | exact (live_keep_trans _ _ _ _ _ _ _ LK2 LK3) ].
    + unfold fp_of. rewrite map_app. apply gk_disj_app; [exact Hd| exact Hdi| exact Hxi].
    + unfold fp_of. rewrite map_app. apply Forall_app. split; [exact Hr| exact Hri].
Qed.

(** Both blocks allocated: the model learns their bytes, gz_look sets up the stream, __asan_memset clears zalloc /
    zfree / opaque, then [glA_z2]. *)
Lemma glA_z1 : forall (Σ2 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x9 : word) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  ASTA RT Σ2 (pin PMb mob) (eq (MS (mkR (wz GLK_M2) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                                      (wz (addr po)) a1 a2 a3 a4 a5 a6 a7 (wz (A + 40)) (wz (A + 48)) x4 (wz (A + 44))
                                      (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) x9
                                      (wz ((A + 44) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
                                   F (wz GLK_M2) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σ2 c s m (glA_O2 pi po) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ2 m ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells asegs m A (hd 0 (addr pi) outp) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz] ->
  glA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (glA_O2 pi po)) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (glA_O2 pi po)) ->
  frm0 fc ->
  rt_frames RT Σ2 = rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - 2 * 134217728 <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + 2)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g)) (glA_O2 pi po) ->
  glA_zcont g (Some pi) (Some po) s glA_Q cf.
Proof using All.
  intros Σ2 PMb mob pi po bsi bso s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x9 cf Hfd Hms Hli Hlo HA FR
         Henv HART Hfr Hrd GH ZS ZQ PM Bi Bo Hd Hr Hfc FRS2 SP2 VS2 CR2 LV2 LK2.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof glA_zparts as (Eain & Hwant & Ezn & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof glA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB.
  unfold glA_O2, glA_O1 in HHB. unfold fp_of in HHB. cbn [map] in HHB.
  inversion HHB as [|? ? Hpo_lo HHB']; subst. inversion HHB' as [|? ? Hpi_lo _]; subst. cbn [fst snd] in Hpo_lo, Hpi_lo.
  pose proof Hr as Hr'. unfold glA_O2, glA_O1 in Hr'. unfold fp_of in Hr'. cbn [map] in Hr'.
  inversion Hr' as [|? ? Hpo_r Hr'']; subst. inversion Hr'' as [|? ? Hpi_r _]; subst. cbn [fst snd] in Hpo_r, Hpi_r.
  assert (Dpo : addr po + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr po).
  { pose proof Hd as Hd'. unfold glA_O2, glA_O1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
    destruct Hd' as [Hd1 _]. rewrite Forall_forall in Hd1. pose proof (Hd1 _ (glA_in_O1 pi _ glA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (Dpi : addr pi + g_want g <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { pose proof Hd as Hd'. unfold glA_O2, glA_O1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
    destruct Hd' as [_ [Hd2 _]]. rewrite Forall_forall in Hd2. pose proof (Hd2 _ glA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ2)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)).
    unfold glA_O2, glA_O1. right. right. left. reflexivity. }
  (* the model learns the bytes of both buffers *)
  unfold glA_zcont.
  apply (FRESHA pi (g_want g) s _ cf (map (fun b => bv_unsigned b) bsi));
    [unfold zlen; rewrite length_map; exact Hli| apply gk_bytes_range|]. cbv beta.
  apply (FRESHA po (g_want g * 2) s _ cf (map (fun b => bv_unsigned b) bso));
    [unfold zlen; rewrite length_map; exact Hlo| apply gk_bytes_range|]. cbv beta.
  (* out, size, avail_in, next_in; to __asan_memset(strm + 64, 0, 24) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (glk_wz3 RT AF);
      first [ exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP2; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo | exact GH | exact ZS | exact MI | lia | ul ]. }
  intros c5 HA5x.
  destruct (ASTA_unpack RT Σ2 _ _ c5 HA5x) as (ms5 & (m5 & u0 & u1 & u2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 &
                                                    -> & FR5 & STK5 & GH5 & ZS5 & MU5 & WM5 & MI5) & HA5).
  clear HA5x.
  (* what the head writes keep *)
  assert (MU5' : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (glA_O2 pi po)) m m5).
  { eapply munch_weaken; [|exact MU5]. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (glA_in_O2 pi po _ glA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m5 _ _ tp lo Henv0 MU5' WM5 MI5) as [Henv5a Hfr5].
  assert (Henv5 : envA Σ2 c s m5 (glA_O2 pi po) (wz (usp + -96)) tp lo)
    by exact (conj Henv5a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m m5 _ lo HART ltac:(rewrite SP2; exact LOW) MU5 WM5).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (ZQ5 : rw_cells asegs m5 (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZQ| exact MU5| exact WM5|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM5 : glA_pm m5).
  { apply (glA_pm_munch m m5 _ PM MU5 WM5). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi5 : u8arr asegs m5 (addr pi) bsi).
  { apply (gk_u8_munch _ m m5 _ bsi Bi MU5 WM5). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi.
    split; [lia| exact I]. }
  assert (Bo5 : u8arr asegs m5 (addr po) bso).
  { apply (gk_u8_munch _ m m5 _ bso Bo MU5 WM5). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpo.
    split; [lia| exact I]. }
  pose proof (Lmono c s s m m5 sp (wz (usp + -96)) [] [] Hfr5 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr5.
  (* __asan_memset(strm + 64, 0, 24): zalloc, zfree, opaque *)
  destruct (asta_unpin RT Σ2 PMb mob _ c5 HA5) as [_ Ho5].
  destruct (gk_split64 m5 (A + 184) jz ZQ5) as (zm & zst & za & zf & zo & zr & ZQ5').
  change [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr] with ([C8 zm; C8 zst] ++ [C8 za; C8 zf; C8 zo] ++ [CB 24 zr])
    in ZQ5'.
  apply rw_cells_app in ZQ5' as (ZQa & ZQbc). apply rw_cells_app in ZQbc as (ZQb & ZQc).
  cbn [cells_size csize Nat.add] in ZQb, ZQc.
  replace (A + 184 + Z.of_nat 16) with (A + 200) in ZQb by lia.
  replace (A + 184 + Z.of_nat 16 + Z.of_nat 24) with (A + 224) in ZQc by lia.
  pose proof (proj2 ZQb) as WZb. cbn [cells_size csize Nat.add] in WZb. change (Z.of_nat 24) with 24 in WZb.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMb mob c5 HA5); [| exact Ho5].
  eapply cps_conseq.
  { exact (MEMSETA Σ2 (pin PMb mob) (wz GLK_MS) (wz (usp + -96)) gp tp u0 u1 u2 (wz A) (wz (A + 136)) (wz (A + 200))
             (wz 0) (wz 24) d3 d4 d5 d6 d7 (wz (A + 40)) (wz (A + 48)) (wz (A + 56)) (wz (A + 44)) (wz SHB)
             (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) (wz ((A + 44) ≫ 3 + SHB))
             s11 u3 u4 u5 u6 F fc m5 (A + 200) 24 (Z_to_bv 8 0) lo
             (pin_fdfs_only PMb mob Hfd) (pin_mat_stable PMb mob Hms) eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia)
             ltac:(split; [intros _; split; [exact (acc_sub asegs m5 A 248 (A + 200) 24
                                                          (proj2 (af_acc_live RT AF Σ2 m5 A 248 ART5 INA)) ltac:(lia)
                                                          ltac:(lia))
                                             | left; exists A, 248; split; [exact INA| lia]]|];
                   split; [intros k Hk; right; right; left; exists A, 248; split; [exact INA| lia]| exact WZb])
             ART5 MI5
             ltac:(unfold call_ok; rewrite ESP1; split; [exact STK5|]; split; [rewrite SP2; exact LOW|];
                   split; [lia|]; split; [lia|]; clear - USP16; Z.div_mod_to_equations; lia)). }
  { intros c0 H0. exact H0. }
  intros c' Hpost. exists Σ2. eexists. split; [exact Hpost|].
  destruct (ASTA_unpack RT Σ2 _ _ c' Hpost) as (ms6 & (m6 & (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 &
                                                            v5 & v6 & F6 & ->) & (ART6 & MI6 & WM6 & STK6) & PRES & BZ)
                                              & HA6).
  rewrite ret_pc_even in HA6 by (unfold GLK_MS; lia).
  rewrite ESP1 in STK6.
  (* the env back by law_A_keep: the memset writes inside the state block *)
  assert (AGR : forall a : word, aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (usp + -96))) (bv_unsigned a) ->
                  aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (usp + -96))) (bv_unsigned a) ->
                  outside (fp_of addr (glA_O2 pi po)) (bv_unsigned a) -> m6 a = m5 a).
  { intros a Hc _ Ho. apply PRES; [exact Hc|]. intros Hin.
    pose proof (outside_in _ _ _ _ Ho (glA_in_O2 pi po _ glA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (HlawA Σ2 Σ2 c s m5 (glA_O2 pi po) (wz (usp + -96)) tp lo s m5 m6 (glA_O2 pi po) (wz (usp + -96)) Henv5
              ART5 (Z.le_refl _) Henv5 ART5 AGR WM6 MI6 ltac:(rewrite ESP1; exact STK6)) as [Henv6a Hfr6].
  pose proof (Lmono c s s m5 m6 sp (wz (usp + -96)) [] [] Hfr6 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr6.
  rewrite ESP1 in PRES.
  assert (CL : forall x, A <= x < A + 200 -> aclient (rt_live RT Σ2) (rt_frames RT Σ2) (usp + -96) x
                                              /\ ~ (A + 200 <= x < A + 200 + 24)).
  { intros x Hx. split; [right; right; left; exists A, 248; split; [exact INA| lia]| lia]. }
  assert (GH6 : rw_cells asegs m6 A (hd (g_want g) (addr pi) (addr po))).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 A _ PRES); [| exact GH5]. intros x Hx. rewrite gz_head_size in Hx. apply CL. lia. }
  assert (ZS6 : rw_cells asegs m6 (A + 136) (zs_head 0 0 ti no ao to p1 p2)).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZS5]. intros x Hx. rewrite zs_head_size in Hx.
    unfold ZSTREAM_PUB in Hx. apply CL. lia. }
  assert (ZQa6 : rw_cells asegs m6 (A + 184) [C8 zm; C8 zst]).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZQa]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply CL. lia. }
  assert (ZQc6 : rw_cells asegs m6 (A + 224) [CB 24 zr]).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZQc]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [right; right; left; exists A, 248; split; [exact INA| lia]| lia]. }
  assert (ZQb6 : rw_cells asegs m6 (A + 200) [C8 (wz 0); C8 (wz 0); C8 (wz 0)]).
  { apply gk_rw_zero3; [exact BZ| exact (wr_at_transport asegs m5 m6 _ _ WZb WM6)]. }
  assert (ZQ6 : rw_cells asegs m6 (A + 184) [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr]).
  { change [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr]
      with ([C8 zm; C8 zst] ++ [C8 (wz 0); C8 (wz 0); C8 (wz 0)] ++ [CB 24 zr]).
    apply rw_cells_app. split; [exact ZQa6|]. cbn [cells_size csize Nat.add].
    replace (A + 184 + Z.of_nat 16) with (A + 200) by lia. apply rw_cells_app. split; [exact ZQb6|].
    cbn [cells_size csize Nat.add]. replace (A + 200 + Z.of_nat 24) with (A + 224) by lia. exact ZQc6. }
  assert (FR6 : rw_cells asegs m6 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact FR5]. intros x Hx. unfold glk_frame in Hx.
    cbn [cells_size csize Nat.add] in Hx. split; [left; ul| lia]. }
  (* the blocks and the path / message are live chunks outside the state block *)
  assert (LIVEO : forall p n, In (p, n) (glA_O2 pi po) -> In (addr p, n) (rt_live RT Σ2)).
  { intros p n Hin. rewrite Forall_forall in Hlive. exact (Hlive (p, n) Hin). }
  assert (PM6 : glA_pm m6).
  { apply (glA_pm_pres _ _ _ _ _ m5 m6 PM5 PRES). intros [x y] Hiv z Hz. cbn [fst snd] in Hz.
    unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p n] & Epn & Hpn). cbn [fst snd] in Epn. injection Epn as <- <-.
    pose proof (LIVEO p n ltac:(unfold glA_O2, glA_O1; right; right; right; exact Hpn))
      as Hl.
    rewrite Forall_forall in Hout. pose proof (Hout _ (in_fp addr _ (p, n) Hpn)) as Ho. cbn [fst snd] in Ho.
    split; [right; right; left; exists (addr p), n; split; [exact Hl| lia]| unfold GZ_STATE_SIZE in Ho; lia]. }
  assert (Bi6 : u8arr asegs m6 (addr pi) bsi).
  { apply (gk_pres_u8 _ _ _ _ _ m5 m6 _ bsi PRES); [| exact Bi5]. intros x Hx. rewrite Hli in Hx.
    pose proof (LIVEO pi (g_want g) ltac:(right; left; reflexivity)) as Hl. unfold GZ_STATE_SIZE in Dpi.
    split; [right; right; left; exists (addr pi), (g_want g); split; [exact Hl| lia]| lia]. }
  assert (Bo6 : u8arr asegs m6 (addr po) bso).
  { apply (gk_pres_u8 _ _ _ _ _ m5 m6 _ bso PRES); [| exact Bo5]. intros x Hx. rewrite Hlo in Hx.
    pose proof (LIVEO po (g_want g * 2) ltac:(left; reflexivity)) as Hl. unfold GZ_STATE_SIZE in Dpo.
    split; [right; right; left; exists (addr po), (g_want g * 2); split; [exact Hl| lia]| lia]. }
  eapply (glA_z2 Σ2 PMb mob pi po bsi bso s m6 F6 fc);
    [ exact Hfd | exact Hms | exact Hli | exact Hlo | exact HA6 | exact FR6
    | exact (conj Henv6a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))) | exact ART6
    | exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr5) Fr6) | exact Hrd | exact GH6 | exact ZS6
    | exact ZQ6 | exact PM6 | exact Bi6 | exact Bo6 | exact Hd | exact Hr | exact Hfc | exact FRS2 | exact SP2
    | exact VS2 | exact CR2 | exact LV2 | exact LK2 ].
Qed.

(** size = 0, from the entry: the frame, malloc(want), in = it, malloc(want * 2), then [glA_z1]. *)
Lemma glA_z0 : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GLK mE)) cf ->
  implMA (gz_look gops gfuel g) sE glA_Q cf.
Proof using All.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof glA_zparts as (Eain & Hwant & Ezn & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HcallE as (ST0 & _ & _ & _ & _).
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI.
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 _] & _).
  pose proof HbZ as (Hcr1 & Hlv1).
  rewrite glA_mc_state in Hcr1.
  pose proof glA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  assert (INA : In (A, 248) (rt_live RT Σ)) by (inversion HliveE; assumption).
  assert (Mw : mcost (g_want g) = 134217728) by (apply glA_mc_small; lia).
  assert (Mw2 : mcost (g_want g * 2) = 134217728) by (apply glA_mc_small; lia).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  apply glA_model_z; [exact Hsz0| lia|].
  (* the entry: the frame, then malloc(want) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. eapply (glk_wz1 RT AF);
      first [ exact HA0 | exact HA8 | exact HAh | exact HartE | exact LOW | exact INA | exact ST0 | exact USPH
            | exact LOS | exact HAlo | exact (af_client_consts RT AF Σ mE HartE) | exact Hhead | exact Hzs | exact MI
            | lia | ul ]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & (m1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 &
                                                   u5 & u6 & -> & FR1 & STK1 & GH1 & ZP1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (Henv1a : env c sE m1 (owned (Some g)) (wz (usp + -96)) tp lo).
  { apply (Lpush c sE mE m1 (owned (Some g)) sp (wz (usp + -96)) tp lo HenvE0); [rewrite ESP1; lia| | exact WM1| exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  pose proof (Lloc c sE mE m1 sp [] (usp - 96) MU1 WM1 ltac:(do 3 eexists; split; [exact HenvE0| lia])) as Fr1.
  assert (ZQ1 : rw_cells asegs m1 (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact Hzz| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM1 : glA_pm m1).
  { apply (glA_pm_munch mE m1 _ (conj Hpath Hmsg) MU1 WM1). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. split; [lia| exact I]. }
  (* malloc(want) *)
  pose proof (MALLOCA (owned (Some g)) (g_want g) ltac:(lia) ltac:(pose proof glA_owned_len; lia)) as MC. unfold call_contract_Au in MC. rewrite Hcpcm in MC.
  eapply implMA_mono.
  { eapply MC. 16: exact HA1.
    - apply unwind_ok_ch. split; [rewrite unsigned_lit by (unfold GLK_M1; lia); exact glA_site1|].
      left. rewrite !unsigned_lit by ul. lia.
    - exact (conj Henv1a (conj HtpE (conj HliveE (conj HclE (conj HcfE HbdE))))).
    - reflexivity.
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite ESP1. split; [exact STK1|]. split; [exact LOW|]. split; [lia|]. split; [lia|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1. lia.
    - lia.
    - rewrite Mw. lia.
    - lia.
    }
  intros rin s1' cf2 (Σ1 & HC & FRS1 & CR1 & SP1 & VS1 & LV1 & LK1). cbv beta.
  destruct (ASTA_unpack RT Σ1 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres1).
  destruct Hres1 as (pi & -> & Ee0 & Hpi0 & Hpi1 & Hwi & (bsi & Hli & Hbi) & Dpi). subst e0.
  cbv beta iota in Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GLK_M1; lia).
  rewrite Mw in CR1.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  pose proof (Hheap _ _ _ _ _ _ _ Henv2a) as HHB2. inversion HHB2 as [|? ? Hpi_lo _]; subst. cbn [fst snd] in Hpi_lo.
  assert (INA1 : In (A, 248) (rt_live RT Σ1)).
  { rewrite Forall_forall in Hlive2. apply (Hlive2 (g_self g, GZ_STATE_SIZE)). right. left. reflexivity. }
  assert (Dpi' : addr pi + g_want g <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { rewrite Forall_forall in Dpi. pose proof (Dpi _ glA_self_owned) as H. cbn [fst snd] in H. lia. }
  assert (FR2 : rw_cells asegs m2 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). intros yq Hyq.
    apply (Labove c sE s1' m1 m2 (wz (usp + -96)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells asegs m2 A (hd 0 inp outp)).
  { apply (rw_cells_keeps _ m1 m2 A _ A (A + GZ_STATE_SIZE) Hk2 glA_self_owned);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH1]. }
  assert (ZP2 : rw_cells asegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m1 m2 _ _ A (A + GZ_STATE_SIZE) Hk2 glA_self_owned);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZP1]. }
  assert (ZQ2 : rw_cells asegs m2 (A + 184) [CB 64 jz]).
  { apply (rw_cells_keeps _ m1 m2 _ _ A (A + GZ_STATE_SIZE) Hk2 glA_self_owned);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ1]. }
  assert (PM2 : glA_pm m2) by (apply (glA_pm_keeps m1 m2 _ PM1 Hk2); exact glA_gzo_owned).
  assert (Bi2 : u8arr asegs m2 (addr pi) bsi) by (split; [exact Hbi| rewrite Hli; exact Hwi]).
  pose proof (Lmono c sE s1' m1 m2 sp (wz (usp + -96)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  (* in = the first block; to malloc(want * 2) *)
  pose proof (asta_pin RT Σ1 _ _ cf2 HC') as HC2.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true HC2).
  { intros ms <-. eapply (glk_wz2 RT AF);
      first [ exact HA0 | exact HA8 | exact HAh | exact ART2 | rewrite SP1; exact LOW | exact INA1 | exact FR2
            | exact STK2 | exact USPH | exact LOS | exact HAlo | exact GH2 | exact ZP2 | exact MI2 | lia | ul ]. }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σ1 _ _ c3 HA3x) as (ms3 & (m3 & w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 &
                                                    w5 & w6 & -> & FR3 & STK3 & GH3 & ZP3 & MU3 & WM3 & MI3) & HA3).
  clear HA3x.
  assert (MU3' : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (glA_O1 pi)) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (glA_in_O1 pi _ glA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s1' m2 m3 (glA_O1 pi) _ tp lo Henv2a MU3' WM3 MI3) as [Henv3a Hfr3].
  assert (ART3 : ART RT Σ1 m3).
  { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 ltac:(rewrite SP1; exact LOW) MU3 WM3).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA1| lia]. }
  assert (ZQ3 : rw_cells asegs m3 (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZQ2| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM3 : glA_pm m3).
  { apply (glA_pm_munch m2 m3 _ PM2 MU3 WM3). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi3 : u8arr asegs m3 (addr pi) bsi).
  { apply (gk_u8_munch _ m2 m3 _ bsi Bi2 MU3 WM3). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi'.
    split; [lia| exact I]. }
  pose proof (Lmono c s1' s1' m2 m3 sp (wz (usp + -96)) [] [] Hfr3 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr3.
  (* malloc(want * 2) *)
  pose proof (MALLOCA (glA_O1 pi) (g_want g * 2) ltac:(lia)
                       ltac:(unfold glA_O1; cbn [length]; pose proof glA_owned_len; lia)) as MC2. unfold call_contract_Au in MC2.
  rewrite Hcpcm in MC2.
  eapply implMA_mono.
  { eapply MC2. 16: exact HA3.
    - apply unwind_ok_ch. split; [rewrite unsigned_lit by (unfold GLK_M2; lia); exact glA_site2|].
      left. rewrite !unsigned_lit by ul. lia.
    - exact (conj Henv3a (conj Htp2 (conj Hlive2 (conj Hcl2 (conj Hcf2 Hbd2))))).
    - reflexivity.
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc2.
    - exact (pin_fdfs_only (fun _ => True) (cfg_model cf2) fdfs_only_true).
    - exact (pin_mat_stable (fun _ => True) (cfg_model cf2) mat_stable_true).
    - exact ART3.
    - unfold call_ok. rewrite ESP1. split; [exact STK3|]. split; [rewrite SP1; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ1 VS1). lia.
    - rewrite FRS1. lia.
    - rewrite Mw2. lia.
    - lia.
    }
  intros rout s2' cf4 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta.
  destruct (ASTA_unpack RT Σ2 _ _ cf4 HC) as (ms4 & (Hpost & Haft) & HC4). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (x0 & x1 & x2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & x3 & x4 & x5 & x6 & F4 & fc4 & m4 &
                     -> & Hfc4 & Henv4 & Hfr4 & Hk4 & Hres2).
  destruct Hres2 as (po & -> & Ef0 & Hpo0 & Hpo1 & Hwo & (bso & Hlo & Hbo) & Dpo). subst f0.
  cbv beta iota in Henv4.
  cbn [ms_mem] in Haft. destruct Haft as (ART4 & MI4 & STK4). rewrite ESP1 in STK4.
  rewrite ret_pc_even in HC4 by (unfold GLK_M2; lia).
  rewrite Mw2 in CR2.
  assert (FR4 : rw_cells asegs m4 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
  { apply (rw_cells_agree_nw asegs m3 m4 _ _ FR3). intros yq Hyq.
    apply (Labove c s1' s2' m3 m4 (wz (usp + -96)) [] yq Hfr4); [rewrite ESP1; lia| exact I]. }
  pose proof (glA_in_O1 pi _ glA_self_owned) as HinA1.
  assert (GH4 : rw_cells asegs m4 A (hd 0 (addr pi) outp)).
  { apply (rw_cells_keeps _ m3 m4 A _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH3]. }
  assert (ZP4 : rw_cells asegs m4 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m3 m4 _ _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZP3]. }
  assert (ZQ4 : rw_cells asegs m4 (A + 184) [CB 64 jz]).
  { apply (rw_cells_keeps _ m3 m4 _ _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ3]. }
  assert (PM4 : glA_pm m4).
  { apply (glA_pm_keeps m3 m4 _ PM3 Hk4). intros iv Hiv. apply glA_in_O1. exact (glA_gzo_owned iv Hiv). }
  assert (Bi4 : u8arr asegs m4 (addr pi) bsi).
  { apply (u8arr_keeps _ m3 m4 (addr pi) (g_want g) bsi Hk4); [| lia| exact Bi3].
    unfold glA_O1, fp_of. cbn [map In fst snd]. left. reflexivity. }
  assert (Bo4 : u8arr asegs m4 (addr po) bso) by (split; [exact Hbo| rewrite Hlo; exact Hwo]).
  pose proof (Lmono c s1' s2' m3 m4 sp (wz (usp + -96)) [] [] Hfr4 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr4.
  pose proof (rd_frame c sE s1' m1 m2 _ [] (g_fd g) Hfr2 (Hrok g eq_refl Hmode)) as Hrd2.
  pose proof (rd_frame c s1' s2' m3 m4 _ [] (g_fd g) Hfr4 Hrd2) as Hrd4.
  eapply (glA_z1 Σ2 (fun _ => True) (cfg_model cf4) pi po bsi bso s2' m4 F4 fc4);
    [ exact fdfs_only_true | exact mat_stable_true | exact Hli | exact Hlo | exact (asta_pin RT Σ2 _ _ cf4 HC4)
    | exact FR4 | exact Henv4 | exact ART4
    | exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) Fr3) Fr4)
    | exact Hrd4 | exact GH4 | exact ZP4 | exact ZQ4 | exact PM4 | exact Bi4 | exact Bo4
    | exact (conj Dpo (conj Dpi Hdisj))
    | apply Forall_cons; [exact (conj Hpo0 Hpo1)| apply Forall_cons; [exact (conj Hpi0 Hpi1)| exact Hrng]]
    | exact Hfc4 | rewrite FRS2; exact FRS1 | rewrite SP2; exact SP1 | rewrite VS2; exact VS1 | lia | lia
    | exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK2) ].
Qed.

End Z.

(** No buffers yet: the handle's cells at the entry, then [glA_z0]. *)
Lemma glA_z : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc -> g_size g = 0 ->
  2 * 134217728 + mcost GIA_STATE_SIZE + crA <= crL /\ (3 + lvA <= lvL)%nat ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GLK mE)) cf ->
  implMA (gz_look gops gfuel g) sE glA_Q cf.
Proof using All.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hz0' HbZ' HA.
  pose proof HgfE as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hmode) as (_ & _ & Eain & _ & _ & _ & _ & _ & _ & Hz0 & _).
  rewrite Eain in Hzs. unfold GZ_OFF_STRM in Hzs. rewrite Hz0' in Hhead.
  unfold gz_zstate in Hz. rewrite (Hz0 Hz0') in Hz. destruct Hz as [jz Hz].
  replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) in Hz by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
  destruct Hmem as (_ & _ & _ & Hpath & Hmsg).
  exact (glA_z0 nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 jz Hhead Hzs Hfields Hpath Hmsg
           Hz Hdisj Hrng Hz0' HbZ' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA).
Qed.

End Paths.

Hypothesis AVAILA :
  gz_avail_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.

Theorem gz_look_okA :
  gz_look_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof using AVAILA MEMSETA INIT2A FRESHA MALLOCA rd_frame zri_frame zrd_frame Hheap Halign HlawA Hres Hnobs AF Hzri Hzrd Hlaws client Hstk Hcpcm Hpca Hpc init2_stack cstack_of cpc_of gbind_mbind gret_mret IRESETA Hsr reset_stack law_errno_cellA.
  unfold gz_look_stmtA, gz_contract_A, call_contract_A. intros g file Hhave.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _ & _ & _ & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  assert (HbN0 : 0 <= cr_of FGz_avail <= cr_of FGz_look /\ (lv_of FGz_avail <= lv_of FGz_look)%nat).
  { pose proof Hres as (_ & Hq0 & Hq1 & Hq2). rewrite glA_mc_state in Hq1. lia. }
  destruct (Z.eq_dec (g_size g) 0) as [Hz0|Hnz0].
  - exact (glA_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ (cr_of FGz_avail) (cr_of FGz_look)
             (lv_of FGz_avail) (lv_of FGz_look) AVAILA HbN0 Henv HART Hcall Hceil Hlo Hfk Hcr Hlvr Hf0
             Hmode Her Hrok Hhave HA8 HAlo t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hz0
             (proj2 (proj2 Hres)) HA).
  - exact (glA_nz ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ (cr_of FGz_avail) (cr_of FGz_look)
             (lv_of FGz_avail) (lv_of FGz_look) AVAILA HbN0 Henv HART Hcall Hceil Hlo Hfk Hcr Hlvr Hf0
             Hmode Her Hrok Hhave HA8 HAlo t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hnz0 HA).
Qed.

Hypothesis AVAIL2A :
  gz_avail_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of.

Theorem gz_look_ok2A :
  gz_look_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of.
Proof using AVAIL2A MEMSETA INIT2A FRESHA MALLOCA rd_frame zri_frame zrd_frame Hheap Halign HlawA Hres lv_of cr_of Hnobs AF Hzri Hzrd Hlaws client Hstk Hcpcm Hpca Hpc init2_stack cstack_of cpc_of gbind_mbind gret_mret IRESETA Hsr reset_stack law_errno_cellA.
  unfold gz_look_stmt2A, call_contract_A. intros g file Hhave Hnz0.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _ & _ & _ & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  exact (glA_nz ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ 0 0 O O AVAIL2A
           (conj (conj (Z.le_refl 0) (Z.le_refl 0)) (le_n O)) Henv HART Hcall Hceil Hlo Hfk Hcr Hlvr Hf0
           Hmode Her Hrok Hhave HA8 HAlo t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hnz0 HA).
Qed.

End Main.
