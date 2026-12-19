(** * Gz.GzStale — a stale caller's buffer (    , the S1 encoding of persist-2045; g-residue, 2026-11-03)

    [GzWrite.in_short]: [next_in] into a caller's buffer whose bytes the model no longer holds, which only gz_write's
    failure arm makes ([GzWrite.src_stale]).               's condition (02:53Z): every other handle's list holds its
    pending bytes. [gz_mem_long] is that lemma (src_long_ok): gz_mem's user clause gives [off + avail_in <= zlen bs], so
    a handle that gz_mem relates is never short, and [GzWrite.in_read_long] then removes the read's pick. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel.
Import ListNotations.
Local Open Scope Z_scope.

Section Stale.
Variable segs : list Segment.
Context {ptr DS IS : Type}.
Variable addr : ptr -> Z.
Variable zrd : bool -> (word -> option byte) -> Z -> DS -> Prop.
Variable zri : (word -> option byte) -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).

(** [GzRel.gz_mem] with its caller's-buffer clause asked only of a handle that is not stale: the relation a failed
    write's handle keeps (gz_write's failure arm forgets the buffer, whose bytes may be gone). *)
Definition gz_mem_e (m : mem) (g : G) (inp outp ni : Z) : Prop :=
  (g_size g <> 0 -> u8arr segs m inp (gz_bytes (b_data (g_in g))))
  /\ (out_live g -> u8arr segs m outp (gz_bytes (b_data (g_out g))))
  /\ (s_ain (g_strm g) <> 0 -> in_short g = false ->
        match s_src (g_strm g) with
        | SrcUser bs off =>
            exists ua, ni = ua + off /\ bytes_at segs m ua (gz_bytes bs)
                       /\ Forall (fun iv => ua + zlen bs <= fst iv \/ snd iv <= ua) (gz_fp addr dblocks iblocks g)
                       /\ 0 < ua /\ ua + zlen bs < 2 ^ 63 /\ 0 <= off /\ off + s_ain (g_strm g) <= zlen bs
        | SrcIn off => 0 <= off /\ off + s_ain (g_strm g) <= zlen (b_data (g_in g))
        end)
  /\ u8arr segs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr segs m (addr p) (gz_bytes (bs ++ [0]))).

(** [GzRel.gz_rel] at [gz_mem_e]. *)
Definition gz_rel_e (m : mem) (A : Z) (g : G) : Prop :=
  exists (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 : list byte),
    rw_cells segs m A
      (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
               (g_size g) (g_want g) inp outp (g_direct g) how start eof past
               (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1)
    /\ rw_cells segs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no how eof past rst ao
    /\ gz_mem_e m g inp outp ni
    /\ gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).

(** [GzRel.gzf_rel] at [gz_rel_e]. *)
Definition gzf_rel_e (m : mem) (file : Z) (f : option G) : Prop :=
  match f with
  | None => file = 0
  | Some g => file = addr (g_self g) /\ gz_rel_e m file g
  end.

Lemma gz_mem_to_e : forall m (g : G) inp outp ni,
  gz_mem segs addr dblocks iblocks m g inp outp ni -> gz_mem_e m g inp outp ni.
Proof.
  intros m g inp outp ni (M1 & M2 & M3 & M4 & M5).
  split; [exact M1|]. split; [exact M2|]. split; [intros Ha _; exact (M3 Ha)|]. split; [exact M4| exact M5].
Qed.

Lemma gz_mem_e_long : forall m (g : G) inp outp ni,
  gz_mem_e m g inp outp ni -> in_short g = false -> gz_mem segs addr dblocks iblocks m g inp outp ni.
Proof.
  intros m g inp outp ni (M1 & M2 & M3 & M4 & M5) Hl.
  split; [exact M1|]. split; [exact M2|]. split; [intros Ha; exact (M3 Ha Hl)|]. split; [exact M4| exact M5].
Qed.

Lemma gz_rel_to_e : forall m A (g : G),
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g -> gz_rel_e m A g.
Proof.
  intros m A g (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 & p1 & p2
                & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact (gz_mem_to_e _ _ _ _ _ H4)|].
  split; [exact H5|]. split; [exact H6| exact H7].
Qed.

Lemma gz_rel_e_long : forall m A (g : G),
  gz_rel_e m A g -> in_short g = false -> gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g.
Proof.
  intros m A g (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 & p1 & p2
                & H1 & H2 & H3 & H4 & H5 & H6 & H7) Hl.
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact (gz_mem_e_long _ _ _ _ _ H4 Hl)|].
  split; [exact H5|]. split; [exact H6| exact H7].
Qed.

Lemma gzf_rel_to_e : forall m file (f : option G),
  gzf_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m file f -> gzf_rel_e m file f.
Proof.
  intros m file [g|] H; cbn in H |- *; [destruct H as [E H]; exact (conj E (gz_rel_to_e _ _ _ H))| exact H].
Qed.

(** gz_write's failure arm: the related handle, with its caller's buffer forgotten, stays related at [gz_rel_e]
    (the machine is unchanged: only the model forgets). *)
Lemma gz_rel_stale : forall m A (g : G), 0 <= s_ain (g_strm g) ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g -> gz_rel_e m A (src_stale g).
Proof.
  intros m A g Ha0 H. unfold src_stale. destruct (s_src (g_strm g)) as [o|bs off] eqn:Es; [exact (gz_rel_to_e _ _ _ H)|].
  destruct H as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 & p1 & p2
                 & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact H1|]. split; [exact H2|].
  split.
  { destruct H3 as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8 _)))))))); [intros _; exact I|].
    (* P1 (gzrel-nx-cand1): a caller's buffer pins nothing; P1d candidate: a caller's buffer means size <> 0 *)
    intros Hw. split; [intros _; first [exact I | (unfold src_stale; rewrite Es; exact I) | (cbn; exact I)]|].
    intros Hs0. exfalso. destruct (proj2 (F9 Hw) Hs0) as [Esi _]. rewrite Es in Esi. discriminate. }
  split.
  { destruct H4 as (M1 & M2 & M3 & M4 & M5).
    split; [exact M1|]. split; [exact M2|].
    split; [| split; [exact M4| exact M5]].
    intros Ha Hs. exfalso. change (s_ain (g_strm g) <> 0) in Ha.
    assert (Hoff : 0 <= off).
    { specialize (M3 Ha). rewrite Es in M3. destruct M3 as (ua & _ & _ & _ & _ & _ & Ho & _). exact Ho. }
    revert Hs. unfold in_short. cbn [s_src s_ain g_strm set_src set_strm].
    rewrite (proj2 (Z.eqb_neq (s_ain (g_strm g)) 0) Ha). cbn [negb andb].
    replace (zlen (@nil Z)) with 0 by reflexivity.
    rewrite (proj2 (Z.ltb_lt 0 (off + s_ain (g_strm g))) ltac:(lia)). discriminate. }
  split; [exact H5|]. split; [exact H6| exact H7].
Qed.

(** src_long_ok: a handle gz_mem relates is not short. *)
Lemma gz_mem_long : forall (m : mem) (g : G) (inp outp ni : Z),
  gz_mem segs addr dblocks iblocks m g inp outp ni -> in_short g = false.
Proof.
  intros m g inp outp ni Hmem. unfold in_short.
  destruct (s_src (g_strm g)) as [off|bs off] eqn:E; [reflexivity|].
  destruct (Z.eqb_spec (s_ain (g_strm g)) 0) as [Z0|NZ]; [reflexivity|].
  destruct Hmem as (_ & _ & Hu & _). specialize (Hu NZ). rewrite E in Hu.
  destruct Hu as (ua & _ & _ & _ & _ & _ & _ & Hl).
  cbn [negb andb]. apply Z.ltb_ge. exact Hl.
Qed.

(** ... and so is a handle gz_rel relates. *)
Lemma gz_rel_long : forall (m : mem) (A : Z) (g : G),
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g -> in_short g = false.
Proof.
  intros m A g (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 & p1 & p2
                & _ & _ & _ & Hmem & _).
  exact (gz_mem_long m g inp outp ni Hmem).
Qed.

(** Nothing pending: not stale. *)
Lemma in_short_ain0 : forall (g : G), s_ain (g_strm g) = 0 -> in_short g = false.
Proof. intros g E. unfold in_short. rewrite E. destruct (s_src (g_strm g)); reflexivity. Qed.

(** The stale handle itself is short (once input is pending). *)
Lemma src_stale_short : forall (g : G) (bs : list Z) (off : Z),
  s_src (g_strm g) = SrcUser bs off -> 0 < s_ain (g_strm g) -> 0 <= off -> in_short (src_stale g) = true.
Proof.
  intros g bs off E Ha Ho. unfold src_stale. rewrite E. unfold in_short. cbn [s_src s_ain g_strm set_src set_strm].
  rewrite (proj2 (Z.eqb_neq (s_ain (g_strm g)) 0) ltac:(lia)). cbn [negb andb]. apply Z.ltb_lt. unfold zlen. cbn [length Z.of_nat].
  lia.
Qed.

End Stale.
