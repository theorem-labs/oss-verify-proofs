(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWCompTop — gz_comp on the instance (gzio model side, D's write half)

    [GzWrite.gz_comp g flush]: gz_init on a fresh handle, then the direct write-out, or (after a pending reset,
    which needs input) the deflate loop, and a new member after Z_FINISH.  [mw_gz_comp]: over [GzM.MOwn.own_g] of
    the handle's blocks, with the write handle's facts [wc_ok] and the cap
    [flen + obound g + 9 * fcost flush + rsv flush <= C],
    nothing reaches [unr]; the result is 0 with no input pending, or -1 (only gz_init's allocation failure),
    [wc_ok] again, and the file plus [obound] of the result under the cap; the ghost moved only at the handle's
    fd and file ([MWMove.wmove]).
    - [obound g]: what the handle can still write with no new input: the pending output, three times the deflate
      state's budget (also while a reset is pending: gzsetparams may run deflateParams then), a fresh handle's
      [3 * HB0] (its first member), and [DW] per pending input byte and per zero of a pending seek (a direct handle
      writes its input as it is).  1.4 (O2): while a reset is pending, a flush with no input starts a new, empty
      member, so a pending reset also reserves a new member's [3 * HB0]; Z_FINISH makes that reserve ([rsv]).
      It is MHandle's section variable [obound], here defined.
    - [9 * fcost flush]: at Z_PARTIAL_FLUSH, Z_SYNC_FLUSH and Z_FULL_FLUSH, the markers deflate may write beyond its
      budget (E1's [FK] per call, at most three calls past the full rounds, weighted by 3: MWComp's [dla]).
    - [rsv flush]: 1.4, the reserve a Z_FINISH leaves for the next member ([3 * HB0]); [wcost] pays it. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzMW Require Import MWFrame MWMove MWLoops MWError MWInit MWComp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section CompTop.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation hblk := (hblk dblocks iblocks).
Local Notation dblk := (dblk dblocks).

Variable dsinv : DS -> Prop.
Variable dlive : DS -> bool.
Variable dbud : DS -> Z.
Variable DK : Z.
Hypothesis DK_pos : 1 <= DK.
Variable FK : Z.
Hypothesis FK_rng : 0 <= FK <= 5.
Local Notation fcost := (fcost FK).
Hypothesis HDEF : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> defl_post dblocks dsinv dlive dbud DK FK d inb ao fl (d_deflate d inb ao fl).
Hypothesis HQUIET : forall d inb ao fl,
  dsinv d -> (dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> (fl = 1 \/ fl = 2 \/ fl = 3) ->
  let '(d1, used, outb, rc) := d_deflate d inb ao fl in 0 < zlen outb < ao -> quiet d_deflate d1 fl.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.

(** A new member's budget (deflateInit2's and deflateReset's state), and what a pending input byte costs. *)
Variable HB0 : Z.
Variable DW : Z.
Hypothesis HB0_nn : 0 <= HB0.
Hypothesis DW_ge : 3 * (HB0 + DK) <= DW.
Hypothesis HRESET : forall d, dsinv d ->
  dsinv (d_reset d) /\ dlive (d_reset d) = true /\ 0 <= dbud (d_reset d) <= HB0 /\ dblk (d_reset d) = dblk d.
Hypothesis DINIT : forall X lv st (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g X s mo /\ R s) (d_init2 lv st)
  (fun r s mo => (match r with
                  | inl d => own_g (dblk d ++ X) s mo /\ (dsinv d /\ dlive d = true /\ 0 <= dbud d <= HB0)
                  | inr _ => own_g X s mo
                  end) /\ R s).

(* ------------------------------------------------------------------------- *)
(* The write handle's facts, its output bound                                *)
(* ------------------------------------------------------------------------- *)

(** The stream facts: a compressing write past gz_init holds its deflate state, which has its invariant and
    budget, and is live while no reset is pending. *)
Definition wz_ok (g : G) : Prop :=
  (comp_live g -> exists d, s_z (g_strm g) = ZDef d)
  /\ (forall d, s_z (g_strm g) = ZDef d -> dsinv d /\ 0 <= dbud d /\ (g_reset g = 0 -> dlive d = true)).

(** The last clause: gz_init sets [size] to [want] (at least 8), and nothing else changes it. *)
Definition wc_ok (g : G) : Prop :=
  g_mode g = GZ_WRITE /\ gz_ok g /\ fresh_ok g /\ msg_ok g /\ out_ok g /\ wz_ok g /\ src_room0 g
  /\ fd_rangeb (g_fd g) = true /\ (g_size g = 0 \/ g_size g = g_want g).

(** A pending seek's zeros ([GzContracts.gz_used]'s skip). *)
Definition skp (g : G) : Z := if g_seek g =? 0 then 0 else g_skip g.

Lemma skp_nn : forall g, gz_ok g -> 0 <= skp g.
Proof.
  intros g Hok. unfold skp. destruct (g_seek g =? 0); [lia|].
  destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _). lia.
Qed.

(** 1.4 (O2): a pending reset's reserve for the next member. *)
Definition rbud (g : G) : Z := if g_reset g =? 0 then 0 else 3 * HB0.

Definition obound (g : G) : Z :=
  (if g_direct g =? 0 then
     (if g_size g =? 0 then 3 * HB0
      else pend g + 3 * zbud dbud g) + rbud g + DW * s_ain (g_strm g)
   else s_ain (g_strm g)) + DW * skp g.

(** The reserve a gz_comp at [flush] may leave (Z_FINISH sets [reset]). *)
Definition rsv (flush : Z) : Z := if flush =? Z_FINISH then 3 * HB0 else 0.

Lemma rsv_nn : forall flush, 0 <= rsv flush.
Proof. intros flush. unfold rsv. destruct (flush =? Z_FINISH); lia. Qed.

Lemma rbud_nn : forall g, 0 <= rbud g.
Proof. intros g. unfold rbud. destruct (g_reset g =? 0); lia. Qed.

(** obound reads only direct, size, reset, the stream, x.next and the pending seek (for the rows that change other
    fields: gzclearerr, gzbuffer; gzseek changes the seek). *)
Lemma obound_frame : forall g g', g_direct g' = g_direct g -> g_size g' = g_size g -> g_reset g' = g_reset g ->
  g_strm g' = g_strm g -> x_next (g_x g') = x_next (g_x g) -> skp g' = skp g -> obound g' = obound g.
Proof.
  intros g g' Ed Es Er Est Ex Esk. unfold obound, pend, zbud, rbud. rewrite Ed, Es, Er, Est, Ex, Esk. reflexivity.
Qed.

Lemma obound_skp : forall g g', g_direct g' = g_direct g -> g_size g' = g_size g -> g_reset g' = g_reset g ->
  g_strm g' = g_strm g -> x_next (g_x g') = x_next (g_x g) -> obound g' + DW * skp g = obound g + DW * skp g'.
Proof. intros g g' Ed Es Er Est Ex. unfold obound, pend, zbud, rbud. rewrite Ed, Es, Er, Est, Ex. lia. Qed.

(** MApiS's [wcost]: what a write call with [k] input bytes may add beyond [obound]: [DW] per byte, and room for
    the flush markers of a gzflush at flush 1-3 (MWComp's [dla], weighted by 3). *)
Definition wcost (k : Z) : Z := DW * k + 9 * FK + 3 * HB0.   (* 1.4: + a Z_FINISH's reserve ([rsv]) *)

Lemma wcost_nn : forall k, 0 <= k -> 0 <= wcost k.
Proof. intros k Hk. unfold wcost. nia. Qed.

(** What gz_comp keeps of the handle. *)
Definition comp_keep (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ g_want g' = g_want g /\ g_direct g' = g_direct g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g
  /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g /\ x_pos (g_x g') = x_pos (g_x g)
  /\ (g_size g <> 0 -> g_size g' = g_size g).

Lemma comp_keep_refl : forall g, comp_keep g g.
Proof. intros g. repeat split; auto. Qed.

(** The loop's handle, from the write handle's facts. *)
Lemma dl_of_wc : forall g, wc_ok g -> g_size g <> 0 -> g_direct g = 0 -> s_ain (g_strm g) < 2 ^ 31 -> dl_ok g.
Proof.
  intros g (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw) Hs Hd Ha.
  assert (Hcl : comp_live g) by (split; [exact Hs | split; [exact Hm | exact Hd]]).
  destruct (Hout Hcl) as (Hxn & Hao & Hna).
  unfold gz_ok in Hok.
  destruct Hok as (_ & _ & _ & _ & _ & Hsz & Hwant & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hain & _ & _ & _ & Hol
                   & _).
  assert (Holv : out_live g) by (split; [exact Hs | right; exact Hd]).
  specialize (Hol Holv). rewrite Hm in Hol. cbn in Hol.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact Hsr | exact Hfd].
Qed.

(** The write handle's facts after the loop (and, with Z_FINISH, a pending reset). *)
Lemma wc_after_loop : forall (g1 g2 : G) d',
  wc_ok g1 -> g_size g1 <> 0 -> g_direct g1 = 0 -> dl_ok g2 -> dl_keep g1 g2 -> s_ain (g_strm g2) = 0 ->
  s_z (g_strm g2) = ZDef d' -> dsinv d' -> 0 <= dbud d' -> (g_reset g2 = 0 -> dlive d' = true) -> wc_ok g2.
Proof.
  intros g1 g2 d' (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw) Hs Hd Hdl Hk Ha Ez Hi Hb Hl.
  destruct Hk as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
                  & K20 & K21 & K22 & K23).
  pose proof Hdl as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8).
  split; [rewrite K4; exact Hm|].
  split.
  { unfold gz_ok in *.
    destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                     & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
    rewrite K2, K3, K4, K5, K6, K7, K8, K9, K11, K12, K13, K14, K15, K16, K17, K18, K19, K20, K21.
    rewrite K7 in D1, D2, D5. unfold in_int in *.
    (* 1.4 (gzok26): [again] as it was, or cleared by a write-out *)
    assert (Hag2 : - 2 ^ 31 <= g_again g2 < 2 ^ 31) by (destruct K23 as [E|E]; rewrite E; lia).
    repeat split; try lia; try assumption.
    intros _. rewrite D2, Hm. cbn. lia. }
  split; [split; [intros E; rewrite K7 in E; contradiction | intros E; rewrite K11 in E; contradiction]|].
  split; [unfold msg_ok; rewrite K21, K22; exact Hmsg|].
  split; [intros _; split; [lia|]; split; lia|].
  split; [split; [intros _; exists d'; exact Ez | intros d0 E0; rewrite Ez in E0; injection E0 as <-;
                  split; [exact Hi|]; split; [exact Hb | exact Hl]]|].
  split; [exact D7|].
  split; [exact D8 | rewrite K7, K8; exact Hsw].
Qed.

(** A pending reset (after Z_FINISH) keeps the facts. *)
Lemma wc_set_reset1 : forall g, wc_ok g -> wc_ok (set_reset 1 g).
Proof.
  intros g (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  split; [exact Hm|].
  split; [unfold gz_ok, in_int in *;
          destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17
                           & O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag);
          cbn; repeat split; try assumption; lia|].
  split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|].
  split; [split; [exact Hz1 | intros d E; destruct (Hz2 d E) as (A & B & _); split; [exact A|]; split; [exact B|];
                  cbn; intros C; discriminate C]|].
  split; [exact Hsr|]. split; [exact Hfd | exact Hsw].
Qed.

(** gz_comp's pending reset: a new member's state, live, its budget at most [HB0]. *)
Lemma wc_reset_step : forall (g : G) d, wc_ok g -> s_z (g_strm g) = ZDef d ->
  wc_ok (set_reset 0 (set_z (ZDef (d_reset d)) g))
  /\ hblk (Some (set_reset 0 (set_z (ZDef (d_reset d)) g))) = hblk (Some g)
  /\ 0 <= dbud (d_reset d) <= HB0.
Proof.
  intros g d (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw) Ez.
  destruct (Hz2 d Ez) as (Hi & Hb & _). destruct (HRESET d Hi) as (Hi' & Hl' & Hb' & Hdb').
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *;
            destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17
                             & O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag);
            cbn; repeat split; try assumption; lia|].
    split; [split; [intros E; destruct (proj1 Hfr E) as [_ Ez0]; rewrite Ez in Ez0; discriminate
                  | intros E; destruct (proj2 Hfr E) as [_ Ez0]; rewrite Ez in Ez0; discriminate]|].
    split; [exact Hmsg|]. split; [exact Hout|].
    split; [split; [intros _; exists (d_reset d); reflexivity
                  | intros d0 E0; cbn in E0; injection E0 as <-; split; [exact Hi'|]; split; [lia | intros _; exact Hl']]|].
    split; [exact Hsr|]. split; [exact Hfd | exact Hsw].
  - split; [|exact Hb']. apply hblk_same. repeat split. cbn. rewrite Ez. cbn. unfold dblk in Hdb'. unfold MHandle.dblk.
    exact Hdb'.
Qed.

Local Notation Pinit := (fun d => dsinv d /\ dlive d = true /\ 0 <= dbud d <= HB0).

(** gz_error's result keeps [again], for gz_ok's 26th conjunct. *)
Lemma ger_again_res : forall (g : G) err msg q, g_again (gz_error_res g err msg q) = g_again g.
Proof.
  intros g err msg q. unfold gz_error_res.
  destruct (g_msg g) as [[p bs]|]; destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR));
    destruct msg as [m|]; try destruct (err =? Z_MEM_ERROR); try destruct q as [q|]; reflexivity.
Qed.

(** gz_init's failure: the facts, the bound and the kept fields as they were, nothing pending. *)
Lemma wc_init_fail : forall (g g' : G), wc_ok g -> g_size g = 0 -> init_fail g g' ->
  wc_ok g' /\ obound g' = obound g /\ comp_keep g g' /\ s_ain (g_strm g') = 0 /\ g_strm g' = g_strm g.
Proof.
  intros g g' Hw Hs (g0 & q & Hg0 & ->).
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  destruct (proj1 Hfr Hs) as [Ha0 Ez0].
  (* what g0 keeps of g *)
  assert (K : g_self g0 = g_self g /\ g_x g0 = g_x g /\ g_mode g0 = g_mode g /\ g_fd g0 = g_fd g
              /\ g_path g0 = g_path g /\ g_size g0 = g_size g /\ g_want g0 = g_want g /\ g_direct g0 = g_direct g
              /\ g_how g0 = g_how g /\ g_start g0 = g_start g /\ g_eof g0 = g_eof g /\ g_past g0 = g_past g
              /\ g_level g0 = g_level g /\ g_strategy g0 = g_strategy g /\ g_reset g0 = g_reset g
              /\ g_skip g0 = g_skip g /\ g_seek g0 = g_seek g /\ g_err g0 = g_err g /\ g_msg g0 = g_msg g
              /\ g_strm g0 = g_strm g /\ (g_direct g <> 0 -> b_ptr (g_out g0) = b_ptr (g_out g))
              (* 1.4 (gzok26) *)
              /\ g_again g0 = g_again g).
  { destruct Hg0 as [->|[(pi & inb & ->)|(pi & inb & po & outb & Hd & ->)]]; cbn; repeat split; auto.
    intros E. exfalso. exact (E Hd). }
  destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
                 & K20 & K21 & K22).
  pose proof (ger_keep_res g0 Z_MEM_ERROR (Some msg_out_of_memory) q) as
    (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15 & L16 & L17 & L18 & L19 & L20 & L21
     & L22).
  destruct (ger_err g0 Z_MEM_ERROR (Some msg_out_of_memory) q) as [Herr Hmsg'].
  set (g' := gz_error_res g0 Z_MEM_ERROR (Some msg_out_of_memory) q) in *.
  assert (Ea : s_ain (g_strm g') = 0) by (rewrite L22, K20; exact Ha0).
  assert (Esz : g_size g' = 0) by (rewrite L8, K6; exact Hs).
  split.
  - split; [rewrite L5, K3; exact Hm|].
    split.
    { unfold gz_ok, in_int in *.
      destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                       & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
      rewrite L2, L3, L5, L6, L7, L8, L9, L12, L13, L14, L15, L16, L17, L18, L19, L20, L21, L22.
      rewrite K2, K3, K4, K5, K6, K7, K8, K9, K10, K11, K12, K13, K14, K15, K16, K17, K20.
      assert (Hh : 0 <= x_have (g_x g') < 2 ^ 31) by (destruct L4 as [E|E]; rewrite E; [rewrite K2|]; lia).
      assert (He : - 2 ^ 31 <= g_err g' < 2 ^ 31) by (unfold Z_MEM_ERROR in Herr; lia).
      assert (Hag' : - 2 ^ 31 <= g_again g' < 2 ^ 31) by (unfold g'; rewrite ger_again_res, K22; exact Hag).
      repeat split; try assumption; try lia.
      all: first [intros Hol; destruct Hol as [E _]; exfalso; exact (E Esz) | intros E; exfalso; exact (E Hs)]. }
    split; [split; [intros _; rewrite L22, K20; exact (conj Ha0 Ez0)
                  | intros E; rewrite L12, K8 in E; destruct (proj2 Hfr E) as [Eo Ez];
                    rewrite L22, K20; split; [rewrite L11, (K21 E); exact Eo | exact Ez]]|].
    split; [exact Hmsg'|].
    split; [intros [E _]; exfalso; exact (E Esz)|].
    split; [split; [intros [E _]; exfalso; exact (E Esz) | intros d E; rewrite L22, K20, Ez0 in E; discriminate]|].
    split; [split; [unfold in_off; rewrite L22, K20; exact (proj1 Hsr) | intros E; exfalso; exact (E Ea)]|].
    split; [rewrite L6, K4; exact Hfd | left; exact Esz].
  - split; [unfold obound, skp, rbud; rewrite L12, K8, Esz, Hs, Ea, Ha0, L19, K15, L20, L21, K16, K17; reflexivity|].
    split; [|split; [exact Ea | rewrite L22, K20; reflexivity]].
    unfold comp_keep. rewrite L1, L5, L6, L7, L9, L12, L17, L18, L20, L21, L3, K1, K3, K4, K5, K7, K8, K13, K14, K16, K17.
    rewrite K2. repeat split; auto. intros E. exfalso. exact (E Hs).
Qed.

(** gz_init's success, compressing: both buffers and the stream; its bound at most the fresh handle's [3 * HB0]. *)
Lemma wc_init_comp : forall (g g0 : G), wc_ok g -> g_size g = 0 -> g_direct g = 0 -> init_comp Pinit g g0 ->
  wc_ok g0 /\ obound g0 <= obound g /\ comp_keep g g0 /\ s_ain (g_strm g0) = 0 /\ g_size g0 <> 0
  /\ g_direct g0 = 0.
Proof.
  intros g g0 Hw Hs Hd (pi & inb & po & outb & d & (Hib & Hil) & (Hob & Hol) & (Hi & Hl & Hb) & ->).
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  destruct (proj1 Hfr Hs) as [Ha0 Ez0].
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  split.
  - split; [exact Hm|].
    split.
    { unfold gz_ok, in_int in *. cbn. rewrite Hm. cbn.
      assert (Li : zlen inb = g_want g * 2) by (unfold zlen; lia).
      assert (Lo : zlen outb = g_want g) by (unfold zlen; lia).
      repeat split; try assumption; try lia. }
    split; [split; [intros E; cbn in E; lia | intros E; cbn in E; contradiction]|].
    split; [exact Hmsg|].
    split; [intros _; cbn; lia|].
    split; [split; [intros _; exists d; reflexivity
                  | intros d0 E0; cbn in E0; injection E0 as <-; split; [exact Hi|]; split; [lia | intros _; exact Hl]]|].
    split; [split; [exact (proj1 Hsr) | intros E; cbn in E; exfalso; exact (E Ha0)]|].
    split; [exact Hfd | right; reflexivity].
  - split.
    { unfold obound, pend, zbud, skp, rbud. cbn. rewrite Hd, Hs, Ha0. cbn.
      replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
      lia. }
    split; [unfold comp_keep; cbn; repeat split; auto; intros E; exfalso; exact (E Hs)|].
    split; [cbn; exact Ha0|]. split; [cbn; lia | cbn; exact Hd].
Qed.

(** gz_init's success, direct: [in] only, nothing to write. *)
Lemma wc_init_dir : forall (g g0 : G), wc_ok g -> g_size g = 0 -> g_direct g <> 0 -> init_dir g g0 ->
  wc_ok g0 /\ obound g0 = obound g /\ comp_keep g g0 /\ s_ain (g_strm g0) = 0 /\ g_size g0 <> 0
  /\ g_direct g0 = g_direct g.
Proof.
  intros g g0 Hw Hs Hd (pi & inb & (Hib & Hil) & ->).
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  destruct (proj1 Hfr Hs) as [Ha0 Ez0]. destruct (proj2 Hfr Hd) as [Eo _].
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  split.
  - split; [exact Hm|].
    split.
    { unfold gz_ok, in_int in *. cbn. rewrite Hm. cbn.
      assert (Li : zlen inb = g_want g * 2) by (unfold zlen; lia).
      repeat split; try assumption; try lia.
      intros Hol. destruct Hol as [_ [Hr|Hr]]; cbn in Hr; [rewrite Hm in Hr; discriminate | contradiction]. }
    split; [split; [intros E; cbn in E; lia | intros _; cbn; split; [exact Eo | exact Ez0]]|].
    split; [exact Hmsg|].
    split; [intros (_ & _ & E); cbn in E; contradiction|].
    split; [split; [intros (_ & _ & E); cbn in E; contradiction | intros d0 E0; cbn in E0; rewrite Ez0 in E0; discriminate]|].
    split; [split; [exact (proj1 Hsr) | intros E; cbn in E; exfalso; exact (E Ha0)]|].
    split; [exact Hfd | right; reflexivity].
  - split; [unfold obound, skp; cbn; replace (g_direct g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hd);
            reflexivity|].
    split; [unfold comp_keep; cbn; repeat split; auto; intros E; exfalso; exact (E Hs)|].
    split; [cbn; exact Ha0|]. split; [cbn; lia | reflexivity].
Qed.

Lemma mspec_bind_mret : forall {A B} (P : assn GSt) (x : A) (f : A -> M GSt B) (Q : B -> assn GSt),
  mspec P (f x) Q -> mspec P (mbind (mret x) f) Q.
Proof. intros A B P x f Q H s mo HP. exact (H s mo HP). Qed.

Lemma comp_keep_trans : forall g1 g2 g3, comp_keep g1 g2 -> comp_keep g2 g3 -> comp_keep g1 g3.
Proof.
  intros g1 g2 g3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12)
         (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
  repeat split; try congruence. intros E. rewrite B12, A12; [reflexivity | exact E | rewrite A12; exact E].
Qed.

Lemma comp_keep_dl : forall g1 g2, dl_keep g1 g2 -> comp_keep g1 g2.
Proof.
  intros g1 g2 (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
                & K20 & K21 & K22 & K23).
  repeat split; auto.
Qed.

(** The direct write-out done: nothing pending, only a pending seek's zeros left to write. *)
Lemma wc_direct_done : forall (g : G), wc_ok g -> g_direct g <> 0 ->
  wc_ok (in_advance (s_ain (g_strm g)) g) /\ obound (in_advance (s_ain (g_strm g)) g) = DW * skp g
  /\ comp_keep g (in_advance (s_ain (g_strm g)) g)
  /\ hblk (Some (in_advance (s_ain (g_strm g)) g)) = hblk (Some g).
Proof.
  intros g (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw) Hd.
  assert (Ea : s_ain (g_strm (in_advance (s_ain (g_strm g)) g)) = 0) by (cbn; lia).
  assert (Ha0 : 0 <= s_ain (g_strm g))
    by (destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H19 & _); lia).
  split.
  - split; [exact Hm|].
    split; [unfold gz_ok, in_int in *;
            destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17
                             & O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag);
            cbn; repeat split; try assumption; lia|].
    split; [split; [intros E; split; [exact Ea | exact (proj2 (proj1 Hfr E))] | exact (proj2 Hfr)]|].
    split; [exact Hmsg|]. split; [exact Hout|].
    split; [split; [exact Hz1 | exact Hz2]|].
    split; [split; [apply in_off_advance; [exact (proj1 Hsr) | lia] | intros E; exfalso; exact (E Ea)]|].
    split; [exact Hfd | exact Hsw].
  - split; [unfold obound; rewrite Ea; replace (g_direct _ =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hd);
            reflexivity|].
    split; [unfold comp_keep; repeat split; auto|].
    apply hblk_same. repeat split.
Qed.

(** 1.4: the write-out loops clear [again] (MWLoops' [wl_again]); nothing here reads it.  gzok26: gz_ok's 26th conjunct reads it, so the new value is the old one or 0 (MWComp's [wl_again_or]). *)
Lemma wc_ok_again : forall (g : G) v, wc_ok g -> (v = g_again g \/ v = 0) -> wc_ok (set_again v g).
Proof.
  intros g v (Hm & Hok & Hfr & Hmsg & Hout & Hz & Hsr & Hfd & Hsw) Hv.
  assert (Hok' : gz_ok (set_again v g)).
  { destruct Hv as [-> | ->]; unfold gz_ok in *; destruct g; cbn in *; unfold in_int in *; intuition lia. }
  split; [exact Hm|]. split; [exact Hok'|].
  exact (conj Hfr (conj Hmsg (conj Hout (conj Hz (conj Hsr (conj Hfd Hsw)))))).
Qed.

Lemma obound_again : forall (g : G) v, obound (set_again v g) = obound g.
Proof. intros g v. reflexivity. Qed.

Lemma comp_keep_again : forall (g g' : G) v, comp_keep g g' -> comp_keep g (set_again v g').
Proof. intros g g' v H. exact H. Qed.

Lemma hblk_set_again : forall (g : G) v, hblk (Some (set_again v g)) = hblk (Some g).
Proof. intros g v. apply hblk_same. repeat split. Qed.

Lemma flen_nn : forall s fd, 0 <= flen s fd.
Proof.
  intros s fd. unfold flen. destruct (gfd s fd) as [e|]; [|lia].
  destruct e as [ch|p off|p off|p off|p off| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try lia; destruct (fs_lookup (gs_fs s) p); lia.
Qed.

(** gz_init when nothing is allocated yet (gz_zero, gz_write and gzprintf start with it, as gz_comp does): the
    facts kept, the bound not raised, the ghost's fd facts kept; -1 only from its allocation failure, with no input
    pending. *)
Definition init_post (Y : list bptr) (g : G) (s0 : GSt) (p : G * Z) (s : GSt) (mo : Model) : Prop :=
  own_g (hblk (Some (fst p)) ++ Y) s mo /\ wc_ok (fst p) /\ comp_keep g (fst p) /\ obound (fst p) <= obound g
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) = flen s0 (g_fd g)
  /\ (snd p = 0 \/ snd p = -1)
  /\ (snd p = 0 -> g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = s_ain (g_strm g))
  /\ (snd p = -1 -> s_ain (g_strm (fst p)) = 0) /\ s_src (g_strm (fst p)) = s_src (g_strm g)
  /\ wmove (g_fd g) s0 s.

Lemma mw_init_step : forall Y (g : G) s0,
  wc_ok g -> wr_roomb s0 (g_fd g) 0 = true ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo)
        (if g_size g =? 0 then gz_init gops g else gret gops (g, 0)) (init_post Y g s0).
Proof.
  intros Y g s0 Hw H0.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  set (R0 := fun s => wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) = flen s0 (g_fd g)
                      /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
  assert (HR0 : ghost_only R0) by (intros s p H; exact H).
  destruct (Z.eqb_spec (g_size g) 0) as [Es|Ns].
  - destruct (proj1 Hfr Es) as [Ha0 Ez0].
    eapply mspec_conseq.
    { apply (mw_gz_init dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
               i_reset i_end Pinit DINIT Y g R0 HR0 Es Ez0 (fun E => proj1 (proj2 Hfr E)) Hmsg ltac:(lia)). }
    + intros s mo [-> Ho]. split; [exact Ho | split; [exact H0 | split; [reflexivity | split; reflexivity]]].
    + intros [g0 r0] s mo [[Ho Hcase] (Hr & Hl & Hfds & Hfs)]. unfold init_post. cbn [fst snd] in *.
      assert (Hm0 : wmove (g_fd g) s0 s) by (apply wmove_same; assumption).
      destruct Hcase as [[Er Hf]|[[Er [Hd Hc]]|[Er [Hd Hc]]]].
      * destruct (wc_init_fail g g0 Hw Es Hf) as (Hw' & Hob & Hk & Ha' & Hst').
        split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [lia|]. split; [exact Hr|].
        split; [exact Hl|]. split; [right; exact Er|].
        split; [intros E; rewrite Er in E; discriminate|]. split; [intros _; exact Ha'|].
        split; [rewrite Hst'; reflexivity | exact Hm0].
      * destruct (wc_init_comp g g0 Hw Es Hd Hc) as (Hw' & Hob & Hk & Ha' & Hs' & _).
        split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [exact Hob|]. split; [exact Hr|].
        split; [exact Hl|]. split; [left; exact Er|].
        split; [intros _; split; [exact Hs' | rewrite Ha', Ha0; reflexivity]|].
        split; [intros E; rewrite Er in E; discriminate|]. split; [|exact Hm0].
        destruct Hc as (pi & inb & po & outb & d & _ & _ & _ & ->). reflexivity.
      * destruct (wc_init_dir g g0 Hw Es Hd Hc) as (Hw' & Hob & Hk & Ha' & Hs' & _).
        split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [lia|]. split; [exact Hr|].
        split; [exact Hl|]. split; [left; exact Er|].
        split; [intros _; split; [exact Hs' | rewrite Ha', Ha0; reflexivity]|].
        split; [intros E; rewrite Er in E; discriminate|]. split; [|exact Hm0].
        destruct Hc as (pi & inb & _ & ->). reflexivity.
  - apply mspec_ret. intros s mo [-> Ho]. unfold init_post. cbn [fst snd].
    split; [exact Ho|]. split; [exact Hw|]. split; [apply comp_keep_refl|]. split; [lia|]. split; [exact H0|].
    split; [reflexivity|]. split; [left; reflexivity|].
    split; [intros _; split; [exact Ns | reflexivity]|]. split; [intros E; discriminate E|].
    split; [reflexivity | apply wmove_refl].
Qed.

(** gz_comp's post (from the state [s0] it starts in). *)
Definition comp_post (Y : list bptr) (g : G) (s0 : GSt) (C : Z) (r : G * Z) (s : GSt) (mo : Model) : Prop :=
  own_g (hblk (Some (fst r)) ++ Y) s mo /\ wc_ok (fst r) /\ comp_keep g (fst r)
  /\ wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) + obound (fst r) <= C
  /\ (snd r = 0 \/ snd r = -1) /\ s_ain (g_strm (fst r)) = 0 /\ (snd r = -1 -> g_size g = 0)
  /\ s_src (g_strm (fst r)) = src_adv (s_src (g_strm g)) (s_ain (g_strm g)) /\ wmove (g_fd g) s0 s.

Lemma comp_keep_reset : forall (g : G) v, comp_keep g (set_reset v g).
Proof. intros g v. repeat split; auto. Qed.

Lemma hblk_set_reset : forall (g : G) v, hblk (Some (set_reset v g)) = hblk (Some g).
Proof. intros g v. apply hblk_same. repeat split. Qed.


(** gz_comp's deflate loop and its Z_FINISH, from a live compressing handle. *)
Lemma mw_comp_tail : forall Y (g g1 : G) d1 s0 s1 mo1 C flush,
  comp_keep g g1 -> wc_ok g1 -> g_size g1 <> 0 -> g_direct g1 = 0 -> g_reset g1 = 0 -> s_z (g_strm g1) = ZDef d1 ->
  s_ain (g_strm g1) < 2 ^ 31 -> 0 <= flush <= Z_BLOCK ->
  own_g (hblk (Some g1) ++ Y) s1 mo1 -> g_fd g1 = g_fd g -> wr_roomb s1 (g_fd g) 0 = true ->
  wmove (g_fd g) s0 s1 -> s_src (g_strm g1) = s_src (g_strm g) -> s_ain (g_strm g1) = s_ain (g_strm g) ->
  flen s1 (g_fd g) + pend g1 + 3 * (dbud d1 + DK * s_ain (g_strm g1)) + 9 * fcost flush + DW * skp g1 + rsv flush
  <= C ->
  C - DW * skp g1 < WFILE_MAX ->   (* 1.4: the writes never spend the pending skip's zeros (gz_zero's rounds) *)
  mspec (fun s mo => s = s1 /\ mo = mo1)
    (gbind gops (gz_dloop gops gfuel gfuel g1 flush Z_OK)
       (fun x => match x with
                 | (g2, r2) => if r2 =? -1 then gret gops (g2, -1)
                               else gret gops (if flush =? Z_FINISH then set_reset 1 g2 else g2, 0)
                 end))
    (comp_post Y g s0 C).
Proof.
  intros Y g g1 d1 s0 s1 mo1 C flush Hk1 Hw1 Hs1 Hd1 Hr1 Ez1 Ha31 Hfl Ho1 Efd H01 Hm1 Hsrc1 Hain1 HC HW.
  pose proof Hw1 as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  destruct (Hz2 d1 Ez1) as (Hi1 & Hb1 & Hl1). specialize (Hl1 Hr1).
  pose proof (dl_of_wc g1 Hw1 Hs1 Hd1 Ha31) as Hdl.
  pose proof Hdl as (_ & _ & _ & _ & _ & (Ha0 & _) & _ & _).
  pose proof (flen_nn s1 (g_fd g)) as Hfl0.
  assert (Hpend : 0 <= pend g1) by (unfold pend; pose proof Hdl as (_ & _ & Hx & _); lia).
  pose proof (skp_nn g1 Hok) as Hsk.
  assert (HDW : 0 <= DW * skp g1) by nia.
  pose proof (Z.mul_nonneg_nonneg DK (s_ain (g_strm g1)) ltac:(lia) Ha0) as HKa.
  pose proof (dla_false_le FK FK_rng (s_aout (g_strm g1)) flush) as Hdla.
  pose proof (dla_nn FK FK_rng false (s_aout (g_strm g1)) flush) as Hdla0.
  pose proof (fcost_rng FK FK_rng flush) as Hfc.
  pose proof (rsv_nn flush) as Hrs.
  cbn [gbind gret gzops].
  eapply mspec_bind.
  { eapply mspec_pre.
    - apply (mw_dloop dblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
               gfuel dsinv dlive dbud DK DK_pos FK FK_rng HDEF HQUIET GFUEL gfuel (hblk (Some g1) ++ Y) g1 d1 s1
               (C - DW * skp g1 - rsv flush) flush Z_OK false Hdl Ez1 Hi1 Hb1 (or_introl Hl1) (or_introl Hl1) Hfl).
      + intros E. discriminate E.
      + unfold WFILE_MAX in HW. lia.
      + rewrite Efd. exact H01.
      + rewrite Efd. lia.
      + lia.
    - intros s mo [-> ->]. split; [reflexivity | exact Ho1]. }
  intros [g2 r2]. apply mspec_pointwise.
  intros s2 mo2 (Ho2 & Er & Hdl2 & Hk2 & Ha2 & Hsrc2 & (d' & Ez2 & Hi2 & Hdb2 & Hb2 & Hl2 & H02 & HC2) & Hm2).
  cbn [fst snd] in *. subst r2. change (0 =? -1) with false. cbv iota.
  rewrite Efd in H02, HC2, Hm2.
  assert (Hb12 : hblk (Some g2) = hblk (Some g1)).
  { apply hblk_same. destruct Hk2 as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16
                                      & K17 & K18 & K19 & K20 & K21 & K22 & K23).
    repeat split; try congruence. rewrite Ez1, Ez2. cbn. unfold MHandle.dblk in *. exact Hdb2. }
  assert (Hr2 : g_reset g2 = 0) by (destruct Hk2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                     & E & _); rewrite E; exact Hr1).
  assert (Hsk2 : skp g2 = skp g1).
  { unfold skp. destruct Hk2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K19 & K20 & _).
    rewrite K19, K20. reflexivity. }
  assert (Hd2 : g_direct g2 = 0) by (destruct Hk2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K11 & _); rewrite K11;
                                     exact Hd1).
  assert (Hs2 : g_size g2 <> 0) by (destruct Hk2 as (_ & _ & _ & _ & _ & _ & K7 & _); rewrite K7; exact Hs1).
  assert (Hob2 : obound g2 <= pend g2 + 3 * dbud d' + DW * skp g1).
  { unfold obound, zbud, rbud. rewrite Hsk2, Hd2, Ha2, Ez2, Hr2.
    replace (g_size g2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs2). cbn. lia. }
  apply mspec_ret. intros s mo [-> ->]. cbn [fst snd].
  destruct (Z.eqb_spec flush Z_FINISH) as [Ef|Nf].
  - (* Z_FINISH: a new member next *)
    assert (Hw2 : wc_ok (set_reset 1 g2)).
    { apply (wc_after_loop (set_reset 1 g1) (set_reset 1 g2) d' (wc_set_reset1 g1 Hw1) Hs1 Hd1 Hdl2); auto.
      all: first [ cbn; intros E; discriminate E
                 | destruct Hk2 as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16
                                    & K17 & K18 & K19 & K20 & K21 & K22 & K23);
                   repeat split; auto; exact K23 ]. }
    split; [rewrite hblk_set_reset, Hb12; exact Ho2|]. split; [exact Hw2|].
    split; [exact (comp_keep_trans g g1 _ Hk1 (comp_keep_trans g1 g2 _ (comp_keep_dl g1 g2 Hk2)
                                                                 (comp_keep_reset g2 1)))|].
    split; [exact H02|].
    (* 1.4 (O2): the pending reset reserves the next member *)
    assert (Eob1 : obound (set_reset 1 g2) = obound g2 + 3 * HB0).
    { unfold obound, rbud, pend, zbud, skp. cbn [set_reset g_reset g_direct g_size g_strm g_x g_seek g_skip].
      rewrite Hr2, Hd2. cbn [Z.eqb]. lia. }
    assert (Ers : rsv flush = 3 * HB0) by (unfold rsv; rewrite Ef; reflexivity).
    split; [cbn [fst]; rewrite Eob1; lia|].
    split; [left; reflexivity|]. split; [exact Ha2|]. split; [intros E; discriminate E|].
    split; [|exact (wmove_trans _ _ _ _ Hm1 Hm2)].
    cbn [fst]. change (s_src (g_strm g2) = src_adv (s_src (g_strm g)) (s_ain (g_strm g))).
    rewrite Hsrc2, Hsrc1, Hain1. reflexivity.
  - (* otherwise: still live *)
    assert (Hw2 : wc_ok g2).
    { apply (wc_after_loop g1 g2 d' Hw1 Hs1 Hd1 Hdl2 Hk2 Ha2 Ez2 Hi2 Hb2). intros _. exact (Hl2 Nf Hl1). }
    split; [rewrite Hb12; exact Ho2|]. split; [exact Hw2|].
    split; [exact (comp_keep_trans g g1 g2 Hk1 (comp_keep_dl g1 g2 Hk2))|].
    split; [exact H02|]. split; [cbn [fst]; lia|].
    split; [left; reflexivity|]. split; [exact Ha2|]. split; [intros E; discriminate E|].
    split; [cbn [fst]; rewrite Hsrc2, Hsrc1, Hain1; reflexivity | exact (wmove_trans _ _ _ _ Hm1 Hm2)].
Qed.

(** gz_comp, with the file cap needed only below the pending skip's zeros (1.4: gz_zero's rounds hand gz_comp
    their zeros while the skip still counts them; gz_comp never writes the skip's budget). *)
Lemma mw_gz_comp_sk : forall Y (g : G) s0 C flush,
  wc_ok g -> 0 <= flush <= Z_BLOCK -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + 9 * fcost flush + rsv flush <= C ->
  C - DW * skp g < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_comp gops gfuel g flush) (comp_post Y g s0 C).
Proof.
  intros Y g s0 C flush Hw Hfl Ha31 H0 HC HW.
  pose proof Hw as (Hm & Hok & Hfr & Hmsg & Hout & (Hz1 & Hz2) & Hsr & Hfd & Hsw).
  pose proof Hok as Hok'. unfold gz_ok in Hok'.
  destruct Hok' as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18
                    & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
  pose proof (flen_nn s0 (g_fd g)) as Hfl0.
  pose proof (fcost_rng FK FK_rng flush) as Hfc.
  pose proof (rsv_nn flush) as Hrs.
  unfold gz_comp. cbn [gbind gret gunr gzops gd_reset].
  set (R0 := fun s => wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) = flen s0 (g_fd g)
                      /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
  assert (HR0 : ghost_only R0) by (intros s p H; exact H).
  eapply mspec_bind with (Q1 := fun p s mo =>
      (snd p = -1 /\ comp_post Y g s0 C p s mo)
      \/ (snd p = 0 /\ own_g (hblk (Some (fst p)) ++ Y) s mo /\ wc_ok (fst p) /\ comp_keep g (fst p)
          /\ g_size (fst p) <> 0 /\ s_ain (g_strm (fst p)) = s_ain (g_strm g)
          /\ obound (fst p) <= obound g /\ R0 s /\ s_src (g_strm (fst p)) = s_src (g_strm g))).
  { destruct (Z.eqb_spec (g_size g) 0) as [Es|Ns].
    - destruct (proj1 Hfr Es) as [Ha0 Ez0].
      eapply mspec_conseq.
      { apply (mw_gz_init dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                 i_reset i_end Pinit DINIT Y g R0 HR0 Es Ez0 (fun E => proj1 (proj2 Hfr E)) Hmsg ltac:(lia)). }
      + intros s mo [-> Ho]. split; [exact Ho | split; [exact H0 | split; [reflexivity | split; reflexivity]]].
      + intros [g0 r0] s mo [[Ho Hcase] (Hr & Hl & Hfds & Hfs)]. cbn [fst snd] in *.
        destruct Hcase as [[Er Hf]|[[Er [Hd Hc]]|[Er [Hd Hc]]]].
        * left. split; [exact Er|].
          destruct (wc_init_fail g g0 Hw Es Hf) as (Hw' & Hob & Hk & Ha' & Hst').
          split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [exact Hr|].
          split; [rewrite Hl, Hob; lia|]. split; [right; exact Er|]. split; [exact Ha'|].
          split; [intros _; exact Es|].
          split; [cbn [fst]; rewrite Hst', Ha0, src_adv_0; reflexivity | apply wmove_same; assumption].
        * right. split; [exact Er|].
          destruct (wc_init_comp g g0 Hw Es Hd Hc) as (Hw' & Hob & Hk & Ha' & Hs' & _).
          split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [exact Hs'|].
          split; [rewrite Ha', Ha0; reflexivity|]. split; [exact Hob|].
          split; [split; [exact Hr | split; [exact Hl | split; [exact Hfds | exact Hfs]]]|].
          destruct Hc as (pi & inb & po & outb & d & _ & _ & _ & ->). reflexivity.
        * right. split; [exact Er|].
          destruct (wc_init_dir g g0 Hw Es Hd Hc) as (Hw' & Hob & Hk & Ha' & Hs' & _).
          split; [exact Ho|]. split; [exact Hw'|]. split; [exact Hk|]. split; [exact Hs'|].
          split; [rewrite Ha', Ha0; reflexivity|]. split; [lia|].
          split; [split; [exact Hr | split; [exact Hl | split; [exact Hfds | exact Hfs]]]|].
          destruct Hc as (pi & inb & _ & ->). reflexivity.
    - apply mspec_ret. intros s mo [-> Ho]. right. cbn [fst snd]. split; [reflexivity|].
      split; [exact Ho|]. split; [exact Hw|]. split; [apply comp_keep_refl|]. split; [exact Ns|].
      split; [reflexivity|]. split; [lia|].
      split; [split; [exact H0 | split; [reflexivity | split; reflexivity]] | reflexivity]. }
  intros [g0 r0]. apply mspec_pointwise. intros s1 mo1 Hcase.
  destruct Hcase as [[Er Hpost]|[Er (Ho1 & Hw0 & Hk0 & Hs0 & Ha0 & Hob0 & (Hr1 & Hl1 & Hfds1 & Hfs1) & Hsrc0)]];
    cbn [fst snd] in *; subst r0.
  { change (-1 =? -1) with true. cbv iota. apply mspec_ret. intros s mo [-> ->]. exact Hpost. }
  change (0 =? -1) with false. cbv iota.
  assert (Hm01 : wmove (g_fd g) s0 s1) by (apply wmove_same; assumption).
  pose proof Hw0 as (Hm0 & Hok0 & Hfr0 & Hmsg0 & Hout0 & (Hz10 & Hz20) & Hsr0 & Hfd0 & Hsw0).
  assert (Efd : g_fd g0 = g_fd g) by (destruct Hk0 as (_ & _ & E & _); exact E).
  assert (Hsk : skp g0 = skp g)
    by (unfold skp; destruct Hk0 as (_ & _ & _ & _ & _ & _ & _ & _ & K9 & K10 & _); rewrite K9, K10; reflexivity).
  assert (HW0 : C - DW * skp g0 < WFILE_MAX) by (rewrite Hsk; exact HW).
  assert (Ha0n : 0 <= s_ain (g_strm g0)) by lia.
  assert (Hfl1 : flen s1 (g_fd g) + obound g0 + 9 * fcost flush + rsv flush <= C) by lia.
  pose proof (skp_nn g0 Hok0) as Hsk0.
  assert (HDW : 0 <= DW * skp g0) by nia.
  destruct (Z.eqb_spec (g_direct g0) 0) as [Hd|Hd].
  - (* compressing *)
    replace (negb (g_direct g0 =? 0)) with false by (rewrite Hd; reflexivity). cbv iota.
    assert (Hcl : comp_live g0) by (split; [exact Hs0 | split; [exact Hm0 | exact Hd]]).
    destruct (Hz10 Hcl) as [d Ez]. destruct (Hz20 d Ez) as (Hi & Hb & Hl).
    assert (Hob0' : obound g0
                    = pend g0 + 3 * dbud d + rbud g0 + DW * s_ain (g_strm g0) + DW * skp g0).
    { unfold obound, zbud. rewrite Hd, Ez. replace (g_size g0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs0).
      reflexivity. }
    assert (Hpend0 : 0 <= pend g0) by (unfold pend; destruct (Hout0 Hcl) as (Hx & _); lia).
    pose proof (Z.mul_le_mono_nonneg_r (3 * DK) DW (s_ain (g_strm g0)) Ha0n ltac:(lia)) as HDK.
    destruct (Z.eqb_spec (g_reset g0) 0) as [Er0|Nr0].
    + (* no reset pending: the loop *)
      assert (Erb : rbud g0 = 0) by (unfold rbud; rewrite Er0; reflexivity).
      replace (negb (g_reset g0 =? 0)) with false by (rewrite Er0; reflexivity). cbv iota.
      apply mspec_bind_mret. cbv beta iota.
      apply (mw_comp_tail Y g g0 d s0 s1 mo1 C flush Hk0 Hw0 Hs0 Hd Er0 Ez ltac:(lia) Hfl Ho1 Efd Hr1 Hm01 Hsrc0
               Ha0).
      * lia.
      * exact HW0.
    + (* a reset pending (1.4, O2): nothing to do without input unless flushing, else a new member *)
      assert (Erb : rbud g0 = 3 * HB0)
        by (unfold rbud; replace (g_reset g0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Nr0); reflexivity).
      replace (negb (g_reset g0 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Nr0). cbv iota.
      destruct ((s_ain (g_strm g0) =? 0) && (flush =? Z_NO_FLUSH)) eqn:Est.
      * apply andb_true_iff in Est. destruct Est as [Ea Ef]. apply Z.eqb_eq in Ea.
        apply mspec_bind_mret. cbv beta iota. apply mspec_ret. intros s mo [-> ->].
        split; [exact Ho1|]. split; [exact Hw0|]. split; [exact Hk0|]. split; [exact Hr1|]. split; [cbn [fst]; lia|].
        split; [left; reflexivity|]. split; [exact Ea|]. split; [intros E; discriminate E|].
        split; [cbn [fst]; rewrite Hsrc0, <- Ha0, Ea, src_adv_0; reflexivity | exact Hm01].
      * rewrite Ez. apply mspec_bind_mret. cbv beta iota.
        destruct (wc_reset_step g0 d Hw0 Ez) as (Hw1 & Hb1 & Hbr).
        apply (mw_comp_tail Y g (set_reset 0 (set_z (ZDef (d_reset d)) g0)) (d_reset d) s0 s1 mo1 C flush
                 (comp_keep_trans g g0 _ Hk0 ltac:(repeat split; auto)) Hw1 Hs0 Hd eq_refl eq_refl ltac:(cbn; lia) Hfl
                 ltac:(rewrite Hb1; exact Ho1) Efd Hr1 Hm01 Hsrc0 Ha0).
        -- assert (Hpp : pend (set_reset 0 (set_z (ZDef (d_reset d)) g0)) = pend g0) by reflexivity.
           assert (Hai : s_ain (g_strm (set_reset 0 (set_z (ZDef (d_reset d)) g0))) = s_ain (g_strm g0))
             by reflexivity.
           assert (Hsp : skp (set_reset 0 (set_z (ZDef (d_reset d)) g0)) = skp g0) by reflexivity.
           rewrite Hpp, Hai, Hsp. lia.
        -- change (skp (set_reset 0 (set_z (ZDef (d_reset d)) g0))) with (skp g0). exact HW0.
  - (* direct: write the pending input as it is *)
    replace (negb (g_direct g0 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hd). cbv iota.
    destruct (wc_direct_done g0 Hw0 Hd) as (Hw' & Hob' & Hk' & Hb').
    assert (Eob : obound g0 = s_ain (g_strm g0) + DW * skp g0)
      by (unfold obound; replace (g_direct g0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hd); reflexivity).
    destruct (Z.eqb_spec (s_ain (g_strm g0)) 0) as [Ea|Na].
    + assert (Hgf : exists n, gfuel = S n) by (destruct gfuel as [|n]; [cbn in GFUEL; lia | exists n; reflexivity]).
      destruct Hgf as [n En]. rewrite En. cbn [gz_direct_loop]. rewrite Ea. cbn [Z.eqb].
      apply mspec_ret. intros s mo [-> ->].
      split; [exact Ho1|]. split; [exact Hw0|]. split; [exact Hk0|]. split; [exact Hr1|]. split; [cbn [fst]; lia|].
      split; [left; reflexivity|]. split; [exact Ea|]. split; [intros E; discriminate E|].
      split; [cbn [fst]; rewrite Hsrc0, <- Ha0, Ea, src_adv_0; reflexivity | exact Hm01].
    + eapply mspec_conseq.
      { apply (mw_direct_loop strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
                 gfuel (hblk (Some g0) ++ Y) g0 s1 (C - DW * skp g0)); cbv zeta.
        - exact Hfd0.
        - exact Ha0n.
        - unfold GZ_MAXPUT. lia.
        - exact (proj2 Hsr0 Na).
        - rewrite Efd. exact Hr1.
        - rewrite Efd. lia.
        - exact HW0. }
      * intros s mo [-> ->]. split; [reflexivity | exact Ho1].
      * intros r s mo (Ho & -> & Hr & Hl & Hmd). rewrite Efd in Hr, Hl, Hmd.
        cbn [fst]. rewrite mw_in_advance_again.
        split; [rewrite hblk_set_again, Hb'; exact Ho|]. split; [exact (wc_ok_again _ _ Hw' (wl_again_or _ _))|].
        split; [exact (comp_keep_again _ _ _ (comp_keep_trans g g0 _ Hk0 Hk'))|]. split; [exact Hr|].
        split; [rewrite obound_again, Hob'; lia|].
        split; [left; reflexivity|]. split; [cbn; lia|]. split; [intros E; discriminate E|].
        split; [|exact (wmove_trans _ _ _ _ Hm01 Hmd)].
        cbn [fst].
        change (src_adv (s_src (g_strm g0)) (s_ain (g_strm g0)) = src_adv (s_src (g_strm g)) (s_ain (g_strm g))).
        rewrite Hsrc0, Ha0. reflexivity.
Qed.

(** gz_comp under the whole cap (the 1.3.1 statement). *)
Lemma mw_gz_comp : forall Y (g : G) s0 C flush,
  wc_ok g -> 0 <= flush <= Z_BLOCK -> s_ain (g_strm g) < 2 ^ 31 ->
  wr_roomb s0 (g_fd g) 0 = true -> flen s0 (g_fd g) + obound g + 9 * fcost flush + rsv flush <= C ->
  C < WFILE_MAX ->
  mspec (fun s mo => s = s0 /\ own_g (hblk (Some g) ++ Y) s mo) (gz_comp gops gfuel g flush) (comp_post Y g s0 C).
Proof.
  intros Y g s0 C flush Hw Hfl Ha31 H0 HC HW. apply mw_gz_comp_sk; try assumption.
  pose proof (skp_nn g (proj1 (proj2 Hw))). pose proof DW_ge. pose proof DK_pos. nia.
Qed.

End CompTop.
