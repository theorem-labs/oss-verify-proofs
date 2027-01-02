(** * Mg3.MgRDecomp — gz_decomp's inflate loop as a step of the read session (       , minigzip S3, 2026-11-03)

    [gz_decomp_loop_ok]: in the session phase (Mg3.MgRInv), each round of GzRead's [gz_decomp_loop] either fails with
    -1 and err = Z_MEM_ERROR (gz_avail at err = Z_MEM_ERROR, or the window's malloc failed), or stops at "unexpected
    end of file" (err Z_BUF_ERROR or Z_MEM_ERROR, nothing else changed), or makes one more inflate call: the call
    sequence grows by one op ([MgISess.i_run_snoc]) whose extra bytes are those gz_avail read since the last call.
    [r2_fit] keeps the codes off Z_DATA_ERROR / Z_STREAM_ERROR / Z_NEED_DICT and the output a prefix of [x]; at
    Z_STREAM_END nothing is pending and the whole file was read.  The bytes produced go to the caller's buffer
    ([user = true], collected in [acc]) or to [out] from offset 0 ([user = false]); either way the bytes returned
    before ([R0]) followed by them are the session's output ([dprod]). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgWFirst MgWClose MgGzLemmas
  MgIStep MgISess MgRFile MgRLoad MgRInv MgRLook.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma SALL_or : forall {St A} (I1 I2 : St -> Prop) (m : @M St A) (P : A -> St -> Prop),
  SALL I1 m P -> SALL I2 m P -> SALL (fun s => I1 s \/ I2 s) m P.
Proof. intros St A I1 I2 m P H1 H2 s [Hs|Hs]; [exact (H1 s Hs)| exact (H2 s Hs)]. Qed.

Lemma firstn_add_lsub : forall (l : list Z) a b, 0 <= a -> 0 <= b ->
  firstn (Z.to_nat (a + b)) l = firstn (Z.to_nat a) l ++ lsub l a b.
Proof.
  intros l a b Ha Hb. unfold lsub. replace (Z.to_nat (a + b)) with (Z.to_nat a + Z.to_nat b)%nat by lia.
  apply firstn_add'.
Qed.

Lemma zlen_firstn : forall (l : list Z) n, 0 <= n -> zlen (firstn (Z.to_nat n) l) = Z.min n (zlen l).
Proof. intros l n H. unfold zlen. rewrite length_firstn. lia. Qed.

Lemma in_avail_len : forall {ptr DS IS} (g : gzst ptr DS IS),
  s_src (g_strm g) = SrcIn (src_off g) -> 0 <= src_off g -> 0 <= s_ain (g_strm g) ->
  src_off g + s_ain (g_strm g) <= zlen (b_data (g_in g)) -> zlen (in_avail g) = s_ain (g_strm g).
Proof. intros ptr DS IS g Hs H0 H1 H2. unfold in_avail. rewrite Hs. cbv iota beta. apply lsub_len; lia. Qed.

Lemma src_in_advance : forall {ptr DS IS} (g : gzst ptr DS IS) k,
  s_src (g_strm g) = SrcIn (src_off g) -> s_src (g_strm (in_advance k g)) = SrcIn (src_off (in_advance k g)).
Proof.
  intros ptr DS IS g k H. unfold in_advance, src_off in *. destruct (s_src (g_strm g)) as [o|bs o]; cbn.
  - reflexivity.
  - discriminate H.
Qed.

Section RDecomp.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Variable fd : Z.
(* #2049 (       m14): the read file is named by its inode (MgRFile m11) *)
Variable p : Fs.ino.
Variable F x : list Z.
Hypothesis R2 : F <> [] -> r2_fit F x.
Hypothesis IS : F <> [] -> istep_fit F.

(** The fields gz_error keeps: all but err and msg.  zlib 1.4 (s2, 2026-11-12): [junk] and [again] join the tuple
    (1.4's gz_error keeps both; it also keeps [x.have], which the tuple's [g_x] already says). *)
Definition gkE (g : G) :=
  (g_self g, g_x g, g_mode g, g_fd g, g_path g, g_size g, g_want g, g_in g, g_out g, g_direct g, g_how g,
   g_start g, g_eof g, g_past g, g_level g, g_strategy g, g_reset g, g_skip g, g_seek g, g_strm g, g_junk g,
   g_again g).

(* zlib 1.4 (s2): the ninth conjunct is [g_skip] (1.3.1: [g_seek]); [junk], [again], [direct] APPENDED *)
Lemma gkE_inv : forall (g g' : G), gkE g' = gkE g ->
  g_x g' = g_x g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_size g' = g_size g /\ g_want g' = g_want g
  /\ g_in g' = g_in g /\ g_out g' = g_out g /\ g_how g' = g_how g /\ g_skip g' = g_skip g /\ g_strm g' = g_strm g
  /\ g_eof g' = g_eof g /\ g_junk g' = g_junk g /\ g_again g' = g_again g /\ g_direct g' = g_direct g.
Proof.
  intros g g' H. unfold gkE in H.
  injection H as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22.
  repeat split; assumption.
Qed.

(** The fields one inflate round keeps: all but the stream, [out]'s bytes and (1.4: output clears it) [junk].
    zlib 1.4 (s2): [again] joins the tuple. *)
Definition gkF (g : G) :=
  (g_self g, g_x g, g_mode g, g_fd g, g_path g, g_size g, g_want g, g_in g, b_ptr (g_out g), g_direct g, g_how g,
   g_start g, g_eof g, g_past g, g_level g, g_strategy g, g_reset g, g_skip g, g_seek g, g_err g, g_msg g,
   g_again g).

(* zlib 1.4 (s2): the eighth conjunct is [g_skip] (1.3.1: [g_seek]); [again] APPENDED *)
Lemma gkF_inv : forall (g g' : G), gkF g' = gkF g ->
  g_x g' = g_x g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_size g' = g_size g /\ g_want g' = g_want g
  /\ g_in g' = g_in g /\ g_how g' = g_how g /\ g_skip g' = g_skip g /\ g_err g' = g_err g
  /\ g_again g' = g_again g.
Proof.
  intros g g' H. unfold gkF in H.
  injection H as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22.
  repeat split; assumption.
Qed.

(** gz_error(Z_BUF_ERROR, msg): err Z_BUF_ERROR, or Z_MEM_ERROR when the message's malloc fails; nothing else. *)
Lemma gz_error_buf : forall (s0 : GSt) (g : G) (m : list Z),
  SALL (gq s0) (gz_error gops g Z_BUF_ERROR (Some m))
    (fun g' s => gq s0 s /\ gkE g' = gkE g /\ (g_err g' = Z_BUF_ERROR \/ g_err g' = Z_MEM_ERROR)).
Proof.
  intros s0 g m. unfold gz_error. cbn [gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun g1 s => gq s0 s /\ gkE g1 = gkE g).
  - destruct (g_msg g) as [[q bs]|].
    + eapply SALL_bind with (Q := fun _ s => gq s0 s).
      * destruct (negb (g_err g =? Z_MEM_ERROR)); [apply g_free_gq| apply ret_gq].
      * intros []. apply SALL_ret. intros s Hs. split; [exact Hs| reflexivity].
    + apply SALL_ret. intros s Hs. split; [exact Hs| reflexivity].
  - (* zlib 1.4: gz_error has no x.have branch *)
    intros g1. cbv zeta.
    replace (Z_BUF_ERROR =? Z_MEM_ERROR) with false by reflexivity. cbv iota.
    apply SALL_hypC. intros Ek.
    eapply SALL_bind; [apply g_malloc_gq|]. intros [q|]; cbv iota.
    + apply SALL_ret. intros s Hs. split; [exact Hs|]. split; [exact Ek| left; reflexivity].
    + apply SALL_ret. intros s Hs. split; [exact Hs|]. split; [exact Ek| right; reflexivity].
Qed.

(** gz_error(Z_MEM_ERROR, msg): err Z_MEM_ERROR, nothing else (zlib 1.4, s2 2026-11-12: [x.have] and [out] are
    kept, so what inflate produced before its allocation failed stays readable). *)
Lemma gz_error_memE : forall (s0 : GSt) (g : G) (m : list Z),
  SALL (gq s0) (gz_error gops g Z_MEM_ERROR (Some m))
    (fun g' s => gq s0 s /\ gkE g' = gkE g /\ g_err g' = Z_MEM_ERROR).
Proof.
  intros s0 g m. unfold gz_error. cbn [gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun g1 s => gq s0 s /\ gkE g1 = gkE g).
  - destruct (g_msg g) as [[q bs]|].
    + eapply SALL_bind with (Q := fun _ s => gq s0 s).
      * destruct (negb (g_err g =? Z_MEM_ERROR)); [apply g_free_gq| apply ret_gq].
      * intros []. apply SALL_ret. intros s Hs. split; [exact Hs| reflexivity].
    + apply SALL_ret. intros s Hs. split; [exact Hs| reflexivity].
  - intros g1. cbv zeta. replace (Z_MEM_ERROR =? Z_MEM_ERROR) with true by reflexivity. cbv iota.
    apply SALL_ret. intros s (Hs & Ek). split; [exact Hs|]. split; [exact Ek| reflexivity].
Qed.

(** The session phase's buffers. *)
Definition dcore (g : G) : Prop := rcommon fd g /\ errok (g_err g) /\ rbufs g /\ g_how g = GZIP.

(** The bytes this gz_decomp produced. *)
Definition dprod (user : bool) (g : G) (acc : list Z) : list Z :=
  if user then acc else lsub (b_data (g_out g)) 0 (s_nout (g_strm g)).

(** The session so far, [R0] followed by [pr] being its output. *)
Definition dsess (g : G) (off : Z) (R0 pr : list Z) : Prop :=
  F <> [] /\ exists q j ops i u codes outs added,
    s_z (g_strm g) = ZInf i /\ i_run (i0_of q j) [] ops = (i, u, codes, outs)
    /\ Forall okc codes /\ Forall (fun o => 0 < iop_ao o <= 2 ^ 31) ops
    /\ in_avail g = u ++ added /\ firstn (Z.to_nat off) F = i_fed ops ++ added
    /\ R0 ++ pr = outs.

(** The room: [had] at the start, spent on [acc] (caller's buffer) or on [out] from 0. *)
Definition dacct (user : bool) (had : Z) (g : G) (acc : list Z) : Prop :=
  if user then s_aout (g_strm g) + zlen acc = had
  else acc = [] /\ 0 <= s_nout (g_strm g) /\ s_nout (g_strm g) + s_aout (g_strm g) = 2 * GZBUFSIZE.

Definition dinv (user : bool) (R0 : list Z) (had : Z) (g : G) (off : Z) (acc : list Z) : Prop :=
  dcore g /\ dsess g off R0 (dprod user g acc) /\ (exists t, x = R0 ++ dprod user g acc ++ t)
  /\ 0 < s_aout (g_strm g) <= 2 ^ 31 /\ dacct user had g acc.

Definition dout (user : bool) (R0 : list Z) (had : Z) (g : G) (off : Z) (acc : list Z) (fin : bool) : Prop :=
  dcore g /\ (exists t, x = R0 ++ dprod user g acc ++ t) /\ 0 <= s_aout (g_strm g) /\ dacct user had g acc
  /\ (if fin then s_ain (g_strm g) = 0 /\ off = zlen F /\ (exists i, s_z (g_strm g) = ZInf i)
      else dsess g off R0 (dprod user g acc)).

(** zlib 1.4 (s2, 2026-11-12): after inflate's allocation failed the session is no longer tracked, but the bytes
    this gz_decomp produced are kept (O5) and are still a prefix of what is left of [x]. *)
Definition ddead (user : bool) (R0 : list Z) (had : Z) (g : G) (acc : list Z) : Prop :=
  rcommon fd g /\ g_err g = Z_MEM_ERROR /\ rzok g /\ (exists t, x = R0 ++ dprod user g acc ++ t)
  /\ 0 <= s_aout (g_strm g) /\ dacct user had g acc /\ 0 <= x_next (g_x g).

(** zlib 1.4 (s2, 2026-11-12): gz_decomp's loop returns C's [ret] (1.3.1's model returned 0 / -1 and a flag):
    inflate's last answer, [state->err] after a failed gz_avail, or the previous answer at the end of the input.
    Either the session is intact ([dout]; the stream ended iff the code is Z_STREAM_END), or inflate's allocation
    failed ([ddead], code Z_MEM_ERROR). *)
Definition dpost (user : bool) (R0 : list Z) (had : Z) (s0 : GSt) (r : G * list Z * Z) (s : GSt) : Prop :=
  exists off', rst fd p F s0 off' s
  /\ ((dout user R0 had (fst (fst r)) off' (snd (fst r)) (snd r =? Z_STREAM_END)
       /\ (snd r = Z_OK \/ snd r = Z_BUF_ERROR \/ snd r = Z_STREAM_END \/ snd r = Z_MEM_ERROR))
      \/ (snd r = Z_MEM_ERROR /\ ddead user R0 had (fst (fst r)) (snd (fst r)))).

(** A session in the loop's invariant is a session at its exit. *)
Lemma dinv_dout : forall user R0 had (g : G) off acc, dinv user R0 had g off acc -> dout user R0 had g off acc false.
Proof.
  intros user R0 had g off acc (Hco & Hs & Hx & Hao & Hac).
  split; [exact Hco|]. split; [exact Hx|]. split; [lia|]. split; [exact Hac| exact Hs].
Qed.

(** gz_error(Z_BUF_ERROR) at "unexpected end of file" leaves the session as it was. *)
Lemma dout_gkE : forall user R0 had (g g' : G) off acc, gkE g' = gkE g -> errok (g_err g') ->
  dinv user R0 had g off acc -> dout user R0 had g' off acc false.
Proof.
  intros user R0 had g g' off acc Ek He' (Hco & Hs & (t & Ex) & Hao & Hac).
  destruct (gkE_inv _ _ Ek) as (Ex' & Em' & Efd' & Esz' & Ew' & Ein' & Eo' & Eh' & Esk' & Es' & _ & _ & Eag' & _).
  assert (Edp : dprod user g' acc = dprod user g acc) by (unfold dprod; rewrite Eo', Es'; reflexivity).
  assert (Eia : in_avail g' = in_avail g) by (unfold in_avail; rewrite Ein', Es'; reflexivity).
  destruct Hco as (Hc & He & Hb & Hh).
  split.
  { split; [unfold rcommon; rewrite Em', Efd', Esk', Ew', Eag'; exact Hc|]. split; [exact He'|].
    split; [unfold rbufs, src_off; rewrite Esz', Ein', Eo', Es', Ex'; exact Hb| rewrite Eh'; exact Hh]. }
  split; [exists t; rewrite Edp; exact Ex|].
  split; [rewrite Es'; lia|].
  split; [unfold dacct; rewrite Es'; exact Hac|].
  rewrite Edp. unfold dsess in *. rewrite Eia, Es'. exact Hs.
Qed.

(** One inflate round's state: the call's effect on [in], the stream and the produced bytes. *)
Lemma call_facts : forall (user : bool) (g1 : G) (acc : list Z) (is' : GISR) (used : Z) (outb : list Z) (had : Z)
    (g3 : G) (acc' : list Z),
  0 <= used <= s_ain (g_strm g1) -> 0 <= zlen outb <= s_aout (g_strm g1) -> dcore g1 -> dacct user had g1 acc ->
  (g3, acc') = (if user then (set_aout (s_aout (g_strm (in_advance used (set_z (ZInf is') g1))) - zlen outb)
                                (in_advance used (set_z (ZInf is') g1)), acc ++ outb)
                else (out_put outb (in_advance used (set_z (ZInf is') g1)), acc)) ->
  gkF g3 = gkF g1 /\ zlen (b_data (g_out g3)) = zlen (b_data (g_out g1)) /\ s_z (g_strm g3) = ZInf is'
  /\ in_avail g3 = skipn (Z.to_nat used) (in_avail g1) /\ src_off g3 = src_off g1 + used
  /\ s_ain (g_strm g3) = s_ain (g_strm g1) - used /\ s_src (g_strm g3) = SrcIn (src_off g3)
  /\ dprod user g3 acc' = dprod user g1 acc ++ outb /\ dacct user had g3 acc'
  /\ s_aout (g_strm g3) = s_aout (g_strm g1) - zlen outb.
Proof.
  intros user g1 acc is' used outb had g3 acc' Hu Ho Hco Hac Epr.
  destruct Hco as (Hc & He & Hb & Hh). pose proof Hb as (Hsz & Hli & Hlo & Hsrc & Hso & Hsb & Hai & Hxn & Hxh).
  set (g2 := in_advance used (set_z (ZInf is') g1)) in Epr.
  assert (Hia2 : in_avail g2 = skipn (Z.to_nat used) (in_avail g1)).
  { unfold g2. rewrite in_avail_advance; [rewrite in_avail_z; reflexivity| rewrite src_off_z; lia| lia]. }
  assert (Eso2 : src_off g2 = src_off g1 + used) by (unfold g2; rewrite src_off_advance, src_off_z; reflexivity).
  assert (Esrc2 : s_src (g_strm g2) = SrcIn (src_off g2)) by (unfold g2; apply src_in_advance; exact Hsrc).
  destruct user; injection Epr as -> ->.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hia2|].
    split; [exact Eso2|]. split; [reflexivity|]. split; [exact Esrc2|]. split; [reflexivity|].
    split; [| reflexivity]. cbn [dacct] in *. cbn [s_aout g_strm set_aout set_strm]. rewrite zlen_app'.
    change (s_aout (g_strm g2)) with (s_aout (g_strm g1)). lia.
  - cbn [dacct] in Hac. destruct Hac as (-> & Hn0 & Hna).
    split; [reflexivity|].
    split; [unfold out_put; cbn [g_out set_aout set_nout set_outb set_out set_strm b_data]; apply zlen_lput;
            change (s_nout (g_strm g2)) with (s_nout (g_strm g1)); lia|].
    split; [reflexivity|]. split; [exact Hia2|].
    split; [exact Eso2|]. split; [reflexivity|]. split; [exact Esrc2|].
    split.
    + unfold dprod, out_put. cbn [g_out g_strm set_aout set_nout set_outb set_out set_strm b_data s_nout].
      change (s_nout (g_strm g2)) with (s_nout (g_strm g1)).
      change (b_data (g_out g2)) with (b_data (g_out g1)).
      rewrite <- (Z.add_0_l (s_nout (g_strm g1))) at 2.
      apply lsub_lput_end; lia.
    + split; [| reflexivity]. cbn [dacct]. unfold out_put. cbn [g_strm set_aout set_nout set_outb set_out set_strm s_nout s_aout].
      change (s_nout (g_strm g2)) with (s_nout (g_strm g1)). change (s_aout (g_strm g2)) with (s_aout (g_strm g1)).
      split; [reflexivity| lia].
Qed.

Lemma errok_be : forall e, e = Z_BUF_ERROR \/ e = Z_MEM_ERROR -> errok e.
Proof. intros e [H|H]; [right; left; exact H| right; right; exact H]. Qed.

(** gz_decomp's first step: fill [in] when it is empty. *)
Lemma decomp_fill : forall (g : G) (user : bool) (acc : list Z) (s0 : GSt) (off : Z) (R0 : list Z) (had : Z),
  dinv user R0 had g off acc ->
  SALL (rst fd p F s0 off) (if s_ain (g_strm g) =? 0 then gz_avail gops gfuel g else mret (g, 0))
    (fun r s => (r = (g, -1) /\ g_err g = Z_MEM_ERROR /\ rst fd p F s0 off s)
                \/ (snd r = 0 /\ exists off1, dinv user R0 had (fst r) off1 acc /\ rst fd p F s0 off1 s)).
Proof.
  (* zlib 1.4 (s2): a failed gz_avail leaves the handle as it is (the post says so: the loop then returns
     [state->err] and gz_decomp still stores x.have / x.next) *)
  intros g user acc s0 off R0 had Hd.
  apply (SALL_fact _ _ _ _ (rst_off fd p F s0 off)). intros Hoff.
  destruct (s_ain (g_strm g) =? 0) eqn:Ea.
  2:{ apply SALL_ret. intros s Hs. right. split; [reflexivity|]. exists off. split; [exact Hd| exact Hs]. }
  apply Z.eqb_eq in Ea.
  pose proof Hd as (Hco & Hs & (t & Ex) & Hao & Hac).
  pose proof Hco as (Hc & He & Hb & Hh). pose proof Hc as (Hm & Hfd & Hsk & Hw & Hag).
  pose proof Hb as (Hsz & Hli & Hlo & Hsrc & Hso & Hsb & Hai & Hxn & Hxh).
  destruct (Z.eq_dec (g_err g) Z_MEM_ERROR) as [Hmem|Hnm].
  { eapply SALL_mono; [apply gz_avail_mem; exact Hmem|]. intros r s (-> & Hs'). left.
    split; [reflexivity|]. split; [exact Hmem| exact Hs']. }
  pose proof (errok_live _ He Hnm) as Hlive.
  eapply SALL_mono.
  { apply gz_avail_0; [exact Hfd| exact Hlive| exact Ea| rewrite Hsz; reflexivity|
      rewrite Hli, Hsz; reflexivity| rewrite Hli; lia| exact Hsrc| exact Hag]. }
  intros [ga ra] s (Er & k & AP & Hr). cbn [fst snd] in *. right. split; [exact Er|]. exists (off + k).
  split; [| exact Hr].
  destruct AP as (Hk & Hia & Hsa' & Hsrc' & Hso' & Hsb' & Hli' & Hka & _).
  destruct (gkA_inv g ga Hka) as (Ex' & Em' & Efd' & Esz' & Ew' & Eo' & Eh' & Esk' & Ee' & Eno & Eao & Ez' & _ & _ & _
                                  & Eag').
  destruct Hs as (HFn & q & j & ops & i & u & codes & outs & added & Hz & Hrun & Hok & Hops & Hia0 & Hfed & Hout).
  rewrite (in_avail_0 g Ea) in Hia0. symmetry in Hia0. apply app_eq_nil in Hia0 as [-> ->].
  rewrite app_nil_r in Hfed.
  assert (Hdp : dprod user ga acc = dprod user g acc) by (unfold dprod; rewrite Eo', Eno; reflexivity).
  split; [| split; [| split; [| split]]].
  - split; [unfold rcommon; rewrite Em', Efd', Esk', Ew', Eag'; exact Hc|]. split; [rewrite Ee'; exact He|].
    split; [| rewrite Eh'; exact Hh].
    unfold rbufs. rewrite Esz', Eo', Ex'.
    split; [exact Hsz|]. split; [lia|]. split; [exact Hlo|]. split; [exact Hsrc'|]. split; [exact Hso'|].
    split; [lia|]. split; [lia|]. split; [exact Hxn| exact Hxh].
  - split; [exact HFn|]. exists q, j, ops, i, [], codes, outs, (lsub F off k).
    split; [rewrite Ez'; exact Hz|]. split; [exact Hrun|]. split; [exact Hok|]. split; [exact Hops|].
    split; [exact Hia|]. split.
    + rewrite firstn_add_lsub by lia. rewrite Hfed. reflexivity.
    + rewrite Hdp. exact Hout.
  - exists t. rewrite Hdp. exact Ex.
  - rewrite Eao. exact Hao.
  - unfold dacct in *. destruct user; [rewrite Eao; exact Hac| rewrite Eno, Eao; exact Hac].
Qed.

(** gz_decomp's loop.  zlib 1.4 (s2, 2026-11-12): the loop carries [had] (avail_out at gz_decomp's entry: any output
    clears [junk]) and the previous answer [rprev], and returns C's [ret]; a failure no longer drops what was
    produced ([dpost]). *)
Theorem gz_decomp_loop_ok : forall (n : nat) (g : G) (user : bool) (acc : list Z) (s0 : GSt) (off : Z)
    (R0 : list Z) (had hd rprev : Z),
  dinv user R0 had g off acc -> okc rprev ->
  SALL (rst fd p F s0 off) (gz_decomp_loop gops gfuel n g user acc hd rprev) (dpost user R0 had s0).
Proof.
  induction n as [|n IH]; intros g user acc s0 off R0 had hd rprev Hd Hrp.
  { cbn [gz_decomp_loop]. apply SALL_unr. }
  cbn [gz_decomp_loop]. cbn [gbind gret gunr gr_opsMg gzopsMg].
  eapply SALL_bind; [exact (decomp_fill g user acc s0 off R0 had Hd)|].
  intros [g1 r1]. cbv beta. cbn [fst snd]. apply SALL_or.
  { (* gz_avail failed (err = Z_MEM_ERROR): the handle as it was, the code is err *)
    apply SALL_pure_l. intros E. injection E as -> ->. apply SALL_pure_l. intros Hmem.
    cbn [Z.eqb]. cbv iota. apply SALL_ret. intros s Hs. exists off. split; [exact Hs|]. left. cbn [fst snd].
    rewrite Hmem. split; [exact (dinv_dout user R0 had g off acc Hd)| right; right; right; reflexivity]. }
  apply SALL_pure_l. intros ->. apply SALL_ex_pre. intros off1. apply SALL_pure_l. intros Hd1.
  cbn [Z.eqb]. cbv iota.
  apply (SALL_fact _ _ _ _ (rst_off fd p F s0 off1)). intros Hoff1.
  pose proof Hd1 as (Hco1 & Hs1 & (t1 & Ex1) & Hao1 & Hac1).
  pose proof Hco1 as (Hc1 & He1 & Hb1 & Hh1).
  pose proof Hc1 as (_ & _ & _ & _ & Hag1).
  pose proof Hb1 as (Hsz1 & Hli1 & Hlo1 & Hsrc1 & Hso1 & Hsb1 & Hai1 & Hxn1 & Hxh1).
  destruct (s_ain (g_strm g1) =? 0) eqn:Ea1; cbv iota.
  - (* unexpected end of file (again is 0): gz_error(Z_BUF_ERROR), the previous answer *)
    rewrite Hag1. cbn [Z.eqb]. cbv iota.
    eapply SALL_bind.
    { apply (SALL_gq_stable _ _ (fun g' _ => gkE g' = gkE g1 /\ (g_err g' = Z_BUF_ERROR \/ g_err g' = Z_MEM_ERROR)));
        [intros s s' Hq Hs; exact (rst_gq fd p F s0 off1 s s' Hq Hs)|].
      intros s1. apply gz_error_buf. }
    intros g'. cbv beta. apply SALL_hypC. intros (Ek & Ee'). apply SALL_ret. intros s Hs.
    exists off1. split; [exact Hs|]. left. cbn [fst snd].
    replace (rprev =? Z_STREAM_END) with false by (destruct Hrp as [-> | ->]; reflexivity).
    split; [exact (dout_gkE user R0 had g1 g' off1 acc Ek (errok_be _ Ee') Hd1)|].
    destruct Hrp as [E | E]; [left; exact E| right; left; exact E].
  - (* the inflate call *)
    apply Z.eqb_neq in Ea1.
    destruct Hs1 as (HFn & q & j & ops & i & u & codes & outs & added & Hz & Hrun & Hok & Hops & Hia & Hfed & Hout).
    rewrite Hz. cbv iota.
    eapply SALL_bind.
    { apply (SALL_gq_stable _ _ (fun r _ => exists a, r = i_step i (in_avail g1) (s_aout (g_strm g1)) a));
        [intros s s' Hq Hs; exact (rst_gq fd p F s0 off1 s s' Hq Hs)|].
      intros s1. eapply SALL_mono; [apply gi_inflate_step|]. intros r s (Hq & a & Er). split; [exact Hq|].
      exists a. exact Er. }
    intros [[[[is' used] outb] rc] zmsg]. cbv beta. apply SALL_hypC. intros (a & Est). symmetry in Est.
    assert (Hzo : 0 <= zlen outb) by (unfold zlen; lia).
    assert (Hlen1 : zlen (in_avail g1) = s_ain (g_strm g1)).
    { apply in_avail_len; [exact Hsrc1| lia| lia| rewrite Hli1; lia]. }
    set (o := mkIOp added (s_aout (g_strm g1)) a).
    assert (Hrun' : i_run (i0_of q j) [] (ops ++ [o])
                    = (is', skipn (Z.to_nat used) (in_avail g1), codes ++ [rc], outs ++ outb)).
    { rewrite i_run_snoc, Hrun. unfold o. cbn [iop_extra iop_ao iop_alloc]. rewrite <- Hia, Est. reflexivity. }
    assert (Hfed' : exists rest, F = i_fed (ops ++ [o]) ++ rest).
    { exists (skipn (Z.to_nat off1) F). rewrite i_fed_snoc. unfold o. cbn [iop_extra]. rewrite <- Hfed.
      symmetry. apply firstn_skipn. }
    assert (Hops' : Forall (fun o => 0 < iop_ao o <= 2 ^ 31) (ops ++ [o])).
    { apply Forall_app. split; [exact Hops|]. constructor; [unfold o; cbn [iop_ao]; lia| constructor]. }
    assert (Hops32 : Forall (fun o => 0 < iop_ao o < 2 ^ 32) (ops ++ [o]))
      by (eapply Forall_impl; [| exact Hops']; intros o0 Ho0; cbv beta in *; lia).
    assert (Hops31 : Forall (fun o => iop_ao o <= 2 ^ 31) (ops ++ [o]))
      by (eapply Forall_impl; [| exact Hops']; intros o0 Ho0; cbv beta in *; lia).
    assert (Hok' : Forall okc (removelast (codes ++ [rc]))) by (rewrite removelast_last; exact Hok).
    assert (Est' : i_step i (u ++ iop_extra o) (iop_ao o) (iop_alloc o) = (is', used, outb, rc, zmsg)).
    { unfold o. cbn [iop_extra iop_ao iop_alloc]. rewrite <- Hia. exact Est. }
    destruct (IS HFn q j ops i u codes outs o is' used outb rc zmsg Hrun Hfed' Hops32 Hok Est') as (Hus & Hob).
    change (iop_extra o) with added in Hus. rewrite <- Hia in Hus. change (iop_ao o) with (s_aout (g_strm g1)) in Hob.
    destruct (R2 HFn q j (ops ++ [o]) is' _ _ _ Hrun' Hfed' Hops32 Hops31 Hok') as (Hrc & (t' & Ex') & Hend).
    rewrite last_last in Hrc, Hend.
    cbv zeta.
    match goal with |- context [if user then ?A else ?B] => remember (if user then A else B) as pr eqn:Epr end.
    destruct pr as [g3' acc']. cbv iota.
    destruct (call_facts user g1 acc is' used outb had g3' acc' ltac:(lia) ltac:(split; [unfold zlen; lia| exact Hob])
                Hco1 Hac1 Epr) as (Ef' & Elo' & Ez3' & Eia3' & Eso3' & Ea3' & Esrc3' & Edp' & Hac3' & Eao3').
    (* zlib 1.4: any output clears [junk]; nothing below reads [junk], so the handle after that store has the
       facts of the handle before it *)
    remember (if s_aout (g_strm g3') <? hd then set_junk 0 g3' else g3') as g3 eqn:E3.
    assert (H3 : g3 = g3' \/ g3 = set_junk 0 g3')
      by (subst g3; destruct (s_aout (g_strm g3') <? hd); [right| left]; reflexivity).
    clear E3.
    assert (T3 : gkF g3 = gkF g1 /\ zlen (b_data (g_out g3)) = zlen (b_data (g_out g1)) /\ s_z (g_strm g3) = ZInf is'
                 /\ in_avail g3 = skipn (Z.to_nat used) (in_avail g1) /\ src_off g3 = src_off g1 + used
                 /\ s_ain (g_strm g3) = s_ain (g_strm g1) - used /\ s_src (g_strm g3) = SrcIn (src_off g3)
                 /\ dprod user g3 acc' = dprod user g1 acc ++ outb /\ dacct user had g3 acc'
                 /\ s_aout (g_strm g3) = s_aout (g_strm g1) - zlen outb).
    { destruct H3 as [-> | ->];
        exact (conj Ef' (conj Elo' (conj Ez3' (conj Eia3' (conj Eso3' (conj Ea3' (conj Esrc3' (conj Edp'
                 (conj Hac3' Eao3'))))))))). }
    destruct T3 as (Ef & Elo & Ez3 & Eia3 & Eso3 & Ea3 & Esrc3 & Edp & Hac3 & Eao3).
    clear Ef' Elo' Ez3' Eia3' Eso3' Ea3' Esrc3' Edp' Hac3' Eao3' H3.
    destruct (gkF_inv _ _ Ef) as (Ex3 & Em3 & Efd3 & Esz3 & Ew3 & Ein3 & Eh3 & Esk3 & Ee3 & Eag3).
    assert (Hc3 : rcommon fd g3) by (unfold rcommon; rewrite Em3, Efd3, Esk3, Ew3, Eag3; exact Hc1).
    assert (Hpx3 : exists t, x = R0 ++ dprod user g3 acc' ++ t).
    { exists t'. rewrite Ex', Edp, <- Hout, <- !app_assoc. reflexivity. }
    replace ((rc =? Z_STREAM_ERROR) || (rc =? Z_NEED_DICT)) with false
      by (destruct Hrc as [-> | [-> | [-> | ->]]]; reflexivity).
    cbv iota.
    destruct (rc =? Z_MEM_ERROR) eqn:Emem; cbv iota.
    + (* Z_MEM_ERROR: the window's malloc failed; what was produced is kept *)
      apply Z.eqb_eq in Emem.
      eapply SALL_bind.
      { apply (SALL_gq_stable _ _ (fun g' _ => gkE g' = gkE g3 /\ g_err g' = Z_MEM_ERROR));
          [intros s s' Hq Hs; exact (rst_gq fd p F s0 off1 s s' Hq Hs)|].
        intros s1. apply gz_error_memE. }
      intros g'. cbv beta. apply SALL_hypC. intros (Ek & He'). apply SALL_ret. intros s Hs.
      exists off1. split; [exact Hs|]. right. cbn [fst snd]. split; [exact Emem|].
      destruct (gkE_inv _ _ Ek) as (Kx & Km & Kf & Ksz & Kw & Kin & Ko & Kh & Ksk & Kst & _ & _ & Kag & _).
      assert (Kdp : dprod user g' acc' = dprod user g3 acc') by (unfold dprod; rewrite Ko, Kst; reflexivity).
      split; [unfold rcommon; rewrite Km, Kf, Ksk, Kw, Kag; exact Hc3|]. split; [exact He'|].
      split; [right; exists is'; rewrite Kst; exact Ez3|].
      split; [destruct Hpx3 as (t3 & Ex3'); exists t3; rewrite Kdp; exact Ex3'|].
      split; [rewrite Kst; lia|].
      split; [unfold dacct; rewrite Kst; exact Hac3|].
      rewrite Kx, Ex3. exact Hxn1.
    + replace (rc =? Z_DATA_ERROR) with false by (destruct Hrc as [-> | [-> | [-> | ->]]]; reflexivity).
      cbv iota.
      assert (Hrc2 : rc = Z_OK \/ rc = Z_BUF_ERROR \/ rc = Z_STREAM_END).
      { destruct Hrc as [E|[E|[E|E]]]; [left; exact E| right; left; exact E| right; right; exact E|].
        subst rc. discriminate Emem. }
      assert (Hcore3 : dcore g3).
      { split; [exact Hc3|]. split; [rewrite Ee3; exact He1|]. split; [| rewrite Eh3; exact Hh1].
        unfold rbufs. rewrite Esz3, Ein3, Elo, Ex3.
        split; [exact Hsz1|]. split; [exact Hli1|]. split; [exact Hlo1|]. split; [exact Esrc3|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hxn1| exact Hxh1]. }
      assert (Hs3 : okc rc -> dsess g3 off1 R0 (dprod user g3 acc')).
      { intros Hrcok. split; [exact HFn|].
        exists q, j, (ops ++ [o]), is', (skipn (Z.to_nat used) (in_avail g1)), (codes ++ [rc]), (outs ++ outb), [].
        split; [exact Ez3|]. split; [exact Hrun'|].
        split; [apply Forall_app; split; [exact Hok| constructor; [exact Hrcok| constructor]]|].
        split; [exact Hops'|]. split; [rewrite app_nil_r; exact Eia3|]. split.
        - rewrite app_nil_r, i_fed_snoc. unfold o. cbn [iop_extra]. exact Hfed.
        - rewrite Edp, <- Hout, app_assoc. reflexivity. }
      destruct (negb (s_aout (g_strm g3) =? 0) && negb (rc =? Z_STREAM_END)) eqn:Ec; cbv iota.
      * (* another round *)
        apply andb_true_iff in Ec as [Ec1 Ec2]. apply negb_true_iff in Ec1, Ec2. apply Z.eqb_neq in Ec1, Ec2.
        assert (Hrcok : okc rc) by (destruct Hrc2 as [E|[E|E]]; [left; exact E| right; exact E| contradiction]).
        apply IH; [| exact Hrcok].
        split; [exact Hcore3|]. split; [exact (Hs3 Hrcok)|]. split; [exact Hpx3|]. split; [lia| exact Hac3].
      * (* gz_decomp_loop returns inflate's answer *)
        apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. left. cbn [fst snd].
        split; [| destruct Hrc2 as [E|[E|E]]; [left; exact E| right; left; exact E| right; right; left; exact E]].
        split; [exact Hcore3|]. split; [exact Hpx3|]. split; [lia|]. split; [exact Hac3|].
        destruct (rc =? Z_STREAM_END) eqn:Ese.
        -- apply Z.eqb_eq in Ese. destruct (Hend Ese) as (Eu & Ef').
           split.
           ++ assert (Hl3 : zlen (in_avail g3) = s_ain (g_strm g3)).
              { apply in_avail_len; [exact Esrc3| lia| lia| rewrite Ein3, Hli1; lia]. }
              rewrite Eia3, Eu in Hl3. change (zlen (@nil Z)) with 0 in Hl3. lia.
           ++ split; [| exists is'; exact Ez3].
              rewrite i_fed_snoc in Ef'. unfold o in Ef'. cbn [iop_extra] in Ef'. rewrite <- Hfed in Ef'.
              apply (f_equal zlen) in Ef'. rewrite zlen_firstn in Ef' by lia. lia.
        -- apply Z.eqb_neq in Ese.
           assert (Hrcok : okc rc) by (destruct Hrc2 as [E|[E|E]]; [left; exact E| right; exact E| contradiction]).
           exact (Hs3 Hrcok).
Qed.

End RDecomp.
