(* SPDX-License-Identifier: MIT *)
(** * GzAS.GzLeafA — GzP.GzLeaf's image-generic facts at the ASan image

    The handle facts S2's leaf walks share, copied from [GzP.GzLeaf] with [psegs] -> [asegs] (their proofs are
    generic in the image): [head_write_ok] (a store into the state block's 128-byte head keeps [env] and the
    handle), [gz_step_want], [api_ok_want], [gztell_rngA], [msg_addr_pos] and [gzf_msg_bytes]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section LeafA.
Context {St ptr DS IS Cl : Type}.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis env_own_write : forall c s m m' O sp tp lo,
  env c s m O sp tp lo ->
  munch (fp_of addr O) m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [].
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

Lemma head_write_okA : forall c s m m' g g' sp tp lo nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  env c s m (owned dblocks iblocks (Some g)) sp tp lo ->
  rw_cells asegs m (addr (g_self g) + GZ_OFF_STRM)
    (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(addr (g_self g), addr (g_self g) + 136)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g')
             (pad0_14 g' pad0) pad1) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gz_ok g' -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  env c s m' (owned dblocks iblocks (Some g')) sp tp lo /\ frame c s s m m' sp []
  /\ gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m' (addr (g_self g)) (Some g').
Proof.
  intros c s m m' g g' sp tp lo nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Henv Hzs Hf Hmem Hz Hdisj Hrng MU WM Hmi Hhead' Hf' Eself Ein Eout Epath Emsg Estrm Esize Emode Edirect
         Hok' Hnz Hhi.
  assert (MU' : munch (head_iv addr g) m m') by (unfold head_iv, GZ_OFF_STRM; exact MU).
  assert (Ealloc : gz_allocs dblocks iblocks g' = gz_allocs dblocks iblocks g).
  { unfold gz_allocs, gz_owned, z_allocs. rewrite Eself, Ein, Eout, Epath, Emsg, Estrm, Esize. reflexivity. }
  destruct (env_own_write c s m m' _ sp tp lo Henv
              (munch_weaken (head_iv addr g) _ m m' (head_sub_fp addr dblocks iblocks g) MU') WM Hmi)
    as [Henv' Hfr].
  split; [cbn [owned]; rewrite Ealloc; exact Henv'|]. split; [exact Hfr|].
  split.
  - split; [rewrite Eself; reflexivity|].
    eapply (gz_rel_head asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
      eassumption.
  - intros g0 E. inversion E; subst g0. split; [exact Hok'|]. split; assumption.
Qed.

Lemma gz_step_want : forall (g : gzst ptr DS IS) w, gz_step (Some g) (Some (set_want w g)) 0.
Proof.
  intros g w. split; [intros E; discriminate|].
  intros g1 g2 E1 E2. inversion E1; inversion E2; subst. unfold gz_used. cbn. repeat (split; [reflexivity|]). lia.
Qed.

Lemma api_ok_want : forall (g : gzst ptr DS IS) w, api_ok (Some g) -> 8 <= w < 2 ^ 30 -> g_size g = 0 ->
  api_ok (Some (set_want w g)).
Proof.
  intros g w Ha Hw Hs g1 E1. inversion E1; subst g1. destruct (Ha g eq_refl) as (Hsrc & Hwr & Her).
  split; [exact Hsrc|].
  split; [intros Hm; destruct (Hwr Hm) as (W1 & W2 & W3 & W4 & W5 & W6 & _);
          exact (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 (or_introl Hs)))))))|].
  intros Hm. destruct (Her Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14).
  (* gz_er's slot 16 reads again, which set_want keeps *)
  cbn [set_want g_how g_direct g_strm g_eof g_x g_size g_want g_fd g_err g_msg g_junk g_out g_again].
  repeat split; try assumption; try lia.
Qed.

Lemma gztell_rngA : forall f : option (gzst ptr DS IS), (forall g, f = Some g -> gz_ok g) -> gz_room f 0 -> - 2 ^ 63 <= gztell f < 2 ^ 63.
Proof.
  intros [g|] Hok Hroom; unfold gztell, gztell64; [| lia].
  specialize (Hok g eq_refl). pose proof (gz_room_ok g 0 Hok Hroom) as R. gz_ok_parts Hok. unfold POS_MAX in *.
  destruct (not_rw g); [lia|]. destruct (negb (g_past g =? 0)); lia.
Qed.

Lemma msg_addr_pos : forall g p bs,
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63.
Proof.
  intros g p bs H E. rewrite Forall_forall in H.
  assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
  { unfold gz_fp, gz_allocs. cbn [fp_of map]. right.
    exact (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
  specialize (H _ Hin). cbn in H. assert (0 <= zlen bs) by (unfold zlen; lia). lia.
Qed.

Lemma gzf_msg_bytes : forall (s : St) m file g p bs,
  gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file (Some g) ->
  g_msg g = Some (p, bs) -> bytes_at asegs m (addr p) (gz_bytes (bs ++ [0])).
Proof.
  intros s m file g p bs [[_ Hrel] _] E.
  destruct Hrel as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & q2 & q3 &
                    _ & _ & _ & Hmem & _).
  destruct Hmem as (_ & _ & _ & _ & Hmsg). exact (proj1 (Hmsg p bs E)).
Qed.

End LeafA.
