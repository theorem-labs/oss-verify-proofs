(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzLeaf — U4: the c1 leaf contracts on gzio_fuzzer's UBSan image

    gzeof, gztell, gzbuffer, gzerror: GzP/GzLeaf's walks, on [usegs] at [GzPcU.gzio_pc_u].  The UBSan code is the
    plain code plus its checks:
    - every function checks the handle's alignment after its NULL test ([andi _, file, 7]): the handle is the
      first block the gz layer owns, 16-aligned ([UTrap.handle_align], from [GzEnvLaws.law_owned_align]);
    - gztell checks [pos + skip] for signed overflow: [gz_room] bounds it;
    - gzerror checks [errnum]'s alignment ([andi _, errnum, 3]), and loads [state->err] again after the store.
      The plain statement has no alignment for [errnum], so gzerror's is proved at [aclient client]: the
      caller's memory given to it is 4-aligned (the harness's [errnum] is an [int] on its stack). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzEnvLaws GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap.
Import ListNotations.
Open Scope Z_scope.

(** The caller's memory a call may write, 4-aligned (gzerror's [errnum] under UBSan). *)
Definition aclient {Cl St : Type} (client : Cl -> St -> word -> Z -> Z -> Prop) : Cl -> St -> word -> Z -> Z -> Prop :=
  fun c s sp E n => client c s sp E n /\ E mod 4 = 0.

Section LeafU.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis frame_refl : forall c s m sp X, frame c s s m m sp X.
Hypothesis env_mem_inv : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv usegs m.
Hypothesis env_own_write : forall c s m m' O sp tp lo,
  env c s m O sp tp lo ->
  munch (fp_of addr O) m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [].
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis client_write : forall c s m m' f file sp tp lo E n,
  env c s m (owned dblocks iblocks f) sp tp lo -> api_ok f ->
  gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f ->
  client c s sp E n -> munch [(E, E + n)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s m' (owned dblocks iblocks f) sp tp lo
  /\ gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m' file f
  /\ frame c s s m m' sp [(E, E + n)].
Hypothesis client_sep : forall c s m O sp tp lo E n,
  env c s m O sp tp lo -> client c s sp E n ->
  Forall (fun iv => E + n <= fst iv \/ snd iv <= E) (fp_of addr O).
Hypothesis Halign : law_owned_align addr env.

Theorem gzeof_ok_u : gzeof_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof using Halign frame_refl gret_mret.
  unfold gzeof_stmt, gz_contract, call_contract. intros f file Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [Hf Ha0] Hlo Hsp Hfc.
  rewrite gret_mret. apply implM_ret. subst a0. unfold gzio_pc_u.
  destruct f as [g|].
  - pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
    pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
    unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 & p1 & p2 &
                      Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead.
    zstep. br K. zstep. zstep. ubr KA.
    zstep. rewrite sx32_wz by lia.
    zstep. zstep. zstep. brf K2.
    + (* mode is not GZ_READ *)
      zstep. zstep. apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
      split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
      split; [| split; [apply gzeof_rng; intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hf0]]. rewrite gzw_wz. f_equal.
      unfold gzeof. destruct (not_rw g); [reflexivity|].
      replace (g_mode g =? GZ_READ) with false; [reflexivity|].
      symmetry. apply Z.eqb_neq. unfold GZ_READ. intros E. apply K2. rewrite E. reflexivity.
    + (* GZ_READ: past *)
      apply mod64_int_eq_l in K2; [|lia|lia].
      destruct Hfields as (_ & _ & _ & Hrd & _). destruct (Hrd K2) as (_ & _ & _ & Epast). subst past.
      zstep. rewrite sx32_wz by lia. zstep.
      apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
      split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
      split; [| split; [apply gzeof_rng; intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hf0]]. rewrite gzw_wz. f_equal.
      unfold gzeof, not_rw. rewrite K2. reflexivity.
  - destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    zstep. try if_lit. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [reflexivity|]. intros g' E; discriminate.
Qed.

Theorem gztell_ok_u : gztell_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof using Halign frame_refl gret_mret.
  unfold gztell_stmt, gz_contract, call_contract. intros f file Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [Hf Ha0] Hlo Hsp Hfc.
  rewrite gret_mret. apply implM_ret. subst a0. unfold gzio_pc_u.
  destruct f as [g|].
  - pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
    pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
    pose proof (gz_room_ok g 0 Hgok Hroom) as Hroom0.
    unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok. unfold POS_MAX in *.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 & p1 & p2 &
                      Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    pose proof (gz_fields_past addr g inp outp nxt start skip ni no how eof past rst ao Hfields) as Ep. subst past.
    pose proof Hfields as (_ & _ & _ & _ & _ & Esk & _). subst skip.
    unfold gz_head in Hhead.
    zstep. zstep. zstep. br K.
    zstep. zstep. ubr KA.
    zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
    + (* GZ_WRITE *)
      apply mod64_int_eq_l in K2; [|lia|lia].
      assert (Hrw : not_rw g = false) by (unfold not_rw; rewrite K2; reflexivity).
      zstep. rewrite sx32_wz by lia. zstep. zstep. brf Ks.
      * apply mod64_int_eq_l in Ks; [|lia|lia]. zstep. zstep. zstep. zstep. zstep. ubr KO.
        zstep.
        apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
        split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
        split; [| split; [apply gztell_rng; [intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hroom]| exact Hf0]].
        rewrite gzw_wz. unfold gztell, gztell64. rewrite Hrw, Ks. f_equal; cbn; try lia.
      * assert (Hs : g_past g <> 0) by (intros E; apply Ks; rewrite E; reflexivity).
        zstep. zstep. zstep. zstep. ubr KO.
        zstep.
        apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
        split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
        split; [| split; [apply gztell_rng; [intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hroom]| exact Hf0]].
        rewrite gzw_wz. unfold gztell, gztell64. rewrite Hrw.
        replace (negb (g_past g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hs). f_equal; cbn; try lia.
    + zstep. zstep. zstep. brf K3.
      * (* neither mode *)
        zstep.
        apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
        split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
        split; [| split; [apply gztell_rng; [intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hroom]| exact Hf0]].
        rewrite gzw_wz. f_equal.
        unfold gztell, gztell64. replace (not_rw g) with true; [reflexivity|].
        symmetry. unfold not_rw. apply negb_true_iff. apply orb_false_iff. split; apply Z.eqb_neq.
        -- unfold GZ_READ. intros E. apply K3. rewrite E. reflexivity.
        -- unfold GZ_WRITE. intros E. apply K2. rewrite E. reflexivity.
      * (* GZ_READ *)
        apply mod64_int_eq_l in K3; [|lia|lia].
        assert (Hrw : not_rw g = false) by (unfold not_rw; rewrite K3; reflexivity).
        zstep. rewrite sx32_wz by lia. zstep. zstep. brf Ks.
        -- apply mod64_int_eq_l in Ks; [|lia|lia]. zstep. zstep. zstep. zstep. zstep. ubr KO.
           zstep.
           apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
           split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
           split; [| split; [apply gztell_rng; [intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hroom]| exact Hf0]].
           rewrite gzw_wz. unfold gztell, gztell64. rewrite Hrw, Ks. f_equal; cbn; try lia.
        -- assert (Hs : g_past g <> 0) by (intros E; apply Ks; rewrite E; reflexivity).
           zstep. zstep. zstep. zstep. ubr KO.
           zstep.
           apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
           split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
           split; [| split; [apply gztell_rng; [intros g0 E0; exact (proj1 (Hok g0 E0))| exact Hroom]| exact Hf0]].
           rewrite gzw_wz. unfold gztell, gztell64. rewrite Hrw.
           replace (negb (g_past g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Hs). f_equal; cbn; try lia.
  - destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    zstep. zstep. zstep. if_lit. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
    split; [rewrite gzw_wz; reflexivity|]. split; [cbn; lia|]. split; [reflexivity|]. intros g' E; discriminate.
Qed.

(** GzLeaf.head_write_ok on [usegs]. *)
Lemma head_write_ok_u : forall c s m m' g g' sp tp lo nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  env c s m (owned dblocks iblocks (Some g)) sp tp lo ->
  rw_cells usegs m (addr (g_self g) + GZ_OFF_STRM)
    (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(addr (g_self g), addr (g_self g) + 136)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  rw_cells usegs m' (addr (g_self g))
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
  /\ gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m' (addr (g_self g)) (Some g').
Proof using zri_frame zrd_frame env_own_write.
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
    eapply (gz_rel_head usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
      eassumption.
  - intros g0 E. inversion E; subst g0. split; [exact Hok'|]. split; assumption.
Qed.

(** gzbuffer: the plain walk, with the handle's alignment check after the NULL test. *)
Theorem gzbuffer_ok_u :
  gzbuffer_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof using Halign zri_frame zrd_frame env_own_write env_mem_inv frame_refl gret_mret.
  unfold gzbuffer_stmt, gz_contract, call_contract. intros f file size Hsz Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [[Hf Ha0] Ha1] Hlo Hsp Hfc.
  subst a0 a1. unfold gzio_pc_u.
  destruct f as [g|].
  - pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
    pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
    unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
    pose proof (env_mem_inv _ _ _ _ _ _ _ Henv) as Hmi.
    pose proof Hrel as Hrel0.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 & p1 & p2 &
                      Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold gzbuffer.
    replace (size >=? 2 ^ 31) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia).
    destruct (not_rw g) eqn:Enr.
    + rewrite gret_mret. apply implM_ret.
      zstep. zstep. zstep. br K. zstep. zstep. ubr KA.
      zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
      * apply mod64_int_eq_l in K2; [|lia|lia]. exfalso. unfold not_rw in Enr. rewrite K2 in Enr. discriminate.
      * zstep. zstep. zstep. brf K3.
        -- zstep. apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
           split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
           split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]| split; [cbn; lia| split; [apply gz_step_same; lia| exact Hapi]]].
        -- apply mod64_int_eq_l in K3; [|lia|lia]. exfalso. unfold not_rw in Enr. rewrite K3 in Enr. discriminate.
    + assert (Hmrw : g_mode g = GZ_WRITE \/ g_mode g = GZ_READ).
      { unfold not_rw in Enr. apply negb_false_iff in Enr. apply orb_true_iff in Enr.
        destruct Enr as [E|E]; apply Z.eqb_eq in E; [right|left]; exact E. }
      destruct (negb (g_size g =? 0)) eqn:Esz.
      * rewrite gret_mret. apply implM_ret.
        assert (Hs0 : g_size g <> 0) by (intros E; rewrite E in Esz; discriminate).
        zstep. zstep. zstep. br K. zstep. zstep. ubr KA.
        zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
        -- zstep. br Kb. zstep. rewrite sx32_wz by lia. zstep. brf Ks.
           ++ zstep. apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
              split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
              split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]| split; [cbn; lia| split; [apply gz_step_same; lia| exact Hapi]]].
           ++ exfalso. lia.
        -- zstep. zstep. zstep. brf K3.
           ++ exfalso. unfold GZ_WRITE, GZ_READ in Hmrw. destruct Hmrw as [E|E]; rewrite E in *;
                [apply K2| apply K3]; reflexivity.
           ++ zstep. br Kb. zstep. rewrite sx32_wz by lia. zstep. brf Ks.
              ** zstep. apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
                 split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
                 split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]| split; [cbn; lia| split; [apply gz_step_same; lia| exact Hapi]]].
              ** exfalso. lia.
      * rewrite gret_mret. apply implM_ret.
        assert (Hs0 : g_size g = 0) by (apply negb_false_iff, Z.eqb_eq in Esz; exact Esz).
        pose proof (keep_intro _ Hzs) as Kzs. clear Hzs.
        pose proof (munch_refl [(file, file + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
        assert (Hok' : gz_ok (set_want (Z.max size 8) g)).
        { unfold gz_ok, out_live in *. cbn [set_want g_x g_mode g_fd g_size g_want g_direct g_how g_start g_eof
            g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm g_in g_out g_path g_again].
          repeat split; try lia; try assumption. }
        zstep. zstep. zstep. br K. zstep. zstep. ubr KA.
        zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
        -- zstep. br Kb. zstep. rewrite sx32_wz by lia. zstep. br Ks.
           zstep. zstep. brf Kc.
           ++ zstep. zstep. zstep.
                 unfold keep in Kzs. rewrite Hfile in MU, Kzs, Hz, Hhead, Hnz, Hhi.
                 replace (Z_to_bv 64 size) with (Z_to_bv 64 (Z.max size 8)) in Hhead by (f_equal; lia).
                 destruct (head_write_ok_u c s m _ g (set_want (Z.max size 8) g) sp tp lo nxt inp outp start skip ni
                             no ti to how eof past rst ao pad0 pad1 p1 p2 Henv Kzs Hfields Hmem Hz Hdisj Hrng MU WM Hmi Hhead Hfields
                             eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hok' Hnz
                             ltac:(unfold GZ_STATE_SIZE; lia)) as (Henv' & Hfr & Hgzf').
                 apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
                 split; [exact Hfc|]. cbn [fst]. split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
                 split; [unfold res_file; cbn [fst snd]; split; [rewrite gzw_wz; reflexivity|]; rewrite Hfile; exact Hgzf'| split; [cbn; lia| split; [apply gz_step_want| apply api_ok_want; [exact Hapi| lia| exact Hs0]]]].
           ++ zstep. zstep. zstep. zstep.
                 unfold keep in Kzs. rewrite Hfile in MU, Kzs, Hz, Hhead, Hnz, Hhi.
                 replace (Z_to_bv 64 8) with (Z_to_bv 64 (Z.max size 8)) in Hhead by (f_equal; lia).
                 destruct (head_write_ok_u c s m _ g (set_want (Z.max size 8) g) sp tp lo nxt inp outp start skip ni
                             no ti to how eof past rst ao pad0 pad1 p1 p2 Henv Kzs Hfields Hmem Hz Hdisj Hrng MU WM Hmi Hhead Hfields
                             eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hok' Hnz
                             ltac:(unfold GZ_STATE_SIZE; lia)) as (Henv' & Hfr & Hgzf').
                 apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
                 split; [exact Hfc|]. cbn [fst]. split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
                 split; [unfold res_file; cbn [fst snd]; split; [rewrite gzw_wz; reflexivity|]; rewrite Hfile; exact Hgzf'| split; [cbn; lia| split; [apply gz_step_want| apply api_ok_want; [exact Hapi| lia| exact Hs0]]]].
        -- zstep. zstep. zstep. brf K3.
           ++ exfalso. unfold GZ_WRITE, GZ_READ in Hmrw. destruct Hmrw as [E|E]; rewrite E in *;
                [apply K2| apply K3]; reflexivity.
           ++ zstep. br Kb. zstep. rewrite sx32_wz by lia. zstep. br Ks.
              zstep. zstep. brf Kc.
              ** zstep. zstep. zstep.
                 unfold keep in Kzs. rewrite Hfile in MU, Kzs, Hz, Hhead, Hnz, Hhi.
                 replace (Z_to_bv 64 size) with (Z_to_bv 64 (Z.max size 8)) in Hhead by (f_equal; lia).
                 destruct (head_write_ok_u c s m _ g (set_want (Z.max size 8) g) sp tp lo nxt inp outp start skip ni
                             no ti to how eof past rst ao pad0 pad1 p1 p2 Henv Kzs Hfields Hmem Hz Hdisj Hrng MU WM Hmi Hhead Hfields
                             eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hok' Hnz
                             ltac:(unfold GZ_STATE_SIZE; lia)) as (Henv' & Hfr & Hgzf').
                 apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
                 split; [exact Hfc|]. cbn [fst]. split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
                 split; [unfold res_file; cbn [fst snd]; split; [rewrite gzw_wz; reflexivity|]; rewrite Hfile; exact Hgzf'| split; [cbn; lia| split; [apply gz_step_want| apply api_ok_want; [exact Hapi| lia| exact Hs0]]]].
              ** zstep. zstep. zstep. zstep.
                 unfold keep in Kzs. rewrite Hfile in MU, Kzs, Hz, Hhead, Hnz, Hhi.
                 replace (Z_to_bv 64 8) with (Z_to_bv 64 (Z.max size 8)) in Hhead by (f_equal; lia).
                 destruct (head_write_ok_u c s m _ g (set_want (Z.max size 8) g) sp tp lo nxt inp outp start skip ni
                             no ti to how eof past rst ao pad0 pad1 p1 p2 Henv Kzs Hfields Hmem Hz Hdisj Hrng MU WM Hmi Hhead Hfields
                             eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hok' Hnz
                             ltac:(unfold GZ_STATE_SIZE; lia)) as (Henv' & Hfr & Hgzf').
                 apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
                 split; [exact Hfc|]. cbn [fst]. split; [exact Henv'|]. split; [exact Hfr|]. split; [apply keeps_nil|].
                 split; [unfold res_file; cbn [fst snd]; split; [rewrite gzw_wz; reflexivity|]; rewrite Hfile; exact Hgzf'| split; [cbn; lia| split; [apply gz_step_want| apply api_ok_want; [exact Hapi| lia| exact Hs0]]]].
  - destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    cbn [gzbuffer]. rewrite gret_mret. apply implM_ret.
    zstep. zstep. zstep. try if_lit. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; reflexivity| exact I]| split; [cbn; lia| split; [split; [intros _; reflexivity| intros g1 g2 E1; discriminate]| intros g1 E1; discriminate]]].
Qed.

Lemma gzf_msg_bytes_u : forall (s : St) m file g p bs,
  gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file (Some g) ->
  g_msg g = Some (p, bs) -> bytes_at usegs m (addr p) (gz_bytes (bs ++ [0])).
Proof using.
  intros s m file g p bs [[_ Hrel] _] E.
  destruct Hrel as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & q2 & q3 &
                    _ & _ & _ & Hmem & _).
  destruct Hmem as (_ & _ & _ & _ & Hmsg). exact (proj1 (Hmsg p bs E)).
Qed.

(** The two strings gzerror returns from rodata: at the same addresses as on the plain image. *)
Lemma oom_bytes_u : forall m, mem_inv usegs m ->
  bytes_at usegs m 0x10669 (gz_bytes (msg_out_of_memory ++ [0])).
Proof using.
  intros m Hmi. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma empty_bytes_u : forall m, mem_inv usegs m -> bytes_at usegs m 0x10368 (gz_bytes ([] ++ [0])).
Proof using.
  intros m Hmi. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

(** gzerror, at [aclient client]: UBSan checks [errnum]'s alignment before the store, and reads [state->err]
    again after it. *)
Theorem gzerror_ok_u :
  gzerror_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    (aclient client).
Proof using Halign client_sep client_write env_mem_inv frame_refl gret_mret.
  unfold gzerror_stmt, gz_contract, call_contract. intros f file E Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [[Hf Ha0] [Ha1 HE]] Hlo Hsp Hfc.
  rewrite gret_mret. apply implM_ret. subst a0 a1. unfold gzio_pc_u.
  destruct f as [g|].
  - pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
    pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
    unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
    pose proof (env_mem_inv _ _ _ _ _ _ _ Henv) as Hmi.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. clear Hzs.
    assert (Hnrw : not_rw g = true -> gzerror (Some g) = (None, None))
      by (intros Hr; unfold gzerror; rewrite Hr; reflexivity).
    assert (Hrwe : not_rw g = false -> gzerror (Some g) =
              (Some (if g_err g =? Z_MEM_ERROR then msg_out_of_memory
                     else match g_msg g with None => [] | Some (_, m0) => m0 end), Some (g_err g)))
      by (intros Hr; unfold gzerror; rewrite Hr; reflexivity).
    assert (Hmp : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63)
      by (intros p bs Em; exact (msg_addr_pos addr dblocks iblocks g p bs Hrng Em)).
    destruct (g_msg g) as [[p bs]|] eqn:Emsg;
      unfold msg_addr in Hhead; rewrite Emsg in Hhead;
      [pose proof (Hmp p bs eq_refl) as Hpp|];
      (destruct (Z.eq_dec E 0) as [HE0|HE0];
       [ subst E
       | destruct (HE HE0) as ((Hcl & HE4) & v & HEc);
         pose proof (client_sep c s m _ sp tp lo E 4 Henv Hcl) as Hsep; cbn [owned gz_allocs fp_of map] in Hsep; apply Forall_inv in Hsep; cbn [fst snd] in Hsep; rewrite <- Hfile in Hsep; unfold GZ_STATE_SIZE in Hsep;
         pose proof HEc as [[_ [HEa [HEb _]]] _]; cbn in HEb;
         pose proof (munch_refl [(E, E + 4)] m) as MU; pose proof (wmono_refl usegs m) as WM ]).
    all: zstep; br K; zstep; zstep; ubr KA; zstep; rewrite sx32_wz by lia; zstep; zstep; zstep; brf K2;
      [ apply mod64_int_eq_l in K2; [|lia|lia];
        assert (Hrw : not_rw g = false) by (unfold not_rw; rewrite K2; reflexivity)
      | zstep; zstep; zstep; brf K3;
        [ assert (Hrw : not_rw g = true)
            by (unfold not_rw; apply negb_true_iff, orb_false_iff; split; apply Z.eqb_neq;
                [ unfold GZ_READ; intros Ee; apply K3; rewrite Ee; reflexivity
                | unfold GZ_WRITE; intros Ee; apply K2; rewrite Ee; reflexivity ]);
          zstep; zstep; apply evt_done; unfold gz_post; do 18 eexists; split; [reflexivity|];
          split; [exact Hfc|]; split; [exact Henv|]; split; [apply frame_refl|]; split; [apply keeps_nil|];
          rewrite (Hnrw Hrw); cbn [fst snd]; split; [exact Hf0| split; [first [intros _; exists v; exact HEc| intros Hc; exfalso; apply Hc; reflexivity]| reflexivity]]
        | apply mod64_int_eq_l in K3; [|lia|lia];
          assert (Hrw : not_rw g = false) by (unfold not_rw; rewrite K3; reflexivity) ] ].
    all: zstep; (lazymatch goal with
                 | MU : munch _ _ _ |- _ => br KE; zstep; zstep; ubr KE4; zstep; rewrite sx32_wz by lia; zstep
                 | _ => try if_lit
                 end).
    all: zstep; rewrite sx32_wz by lia; zstep; zstep; brf Ke.
    all: lazymatch goal with
         | Ke : g_err _ mod _ <> _ |- _ =>
             zstep;
             lazymatch goal with
             | Hpp : 0 < addr _ < _ |- _ => zstep; first [br Km | idtac]; zstep
             | _ => zstep; first [if_lit | idtac]; zstep; zstep; zstep
             end
         | Ke : g_err _ mod _ = _ |- _ => zstep; zstep; zstep
         end.
    all: apply evt_done; unfold gz_post; do 18 eexists; split; [reflexivity|]; split; [exact Hfc|];
         rewrite (Hrwe Hrw); try rewrite Emsg; cbn [fst snd].
    all: lazymatch goal with
         | MU : munch _ _ _ |- _ =>
             destruct (client_write c s m _ (Some g) file sp tp lo E 4 Henv Hapi Hf0 Hcl MU WM Hmi)
               as (Henv' & Hgzf' & Hfr);
             split; [exact Henv'|];
             split; [replace (E =? 0) with false by (symmetry; apply Z.eqb_neq; exact HE0); exact Hfr|];
             split; [apply keeps_nil|];
             split; [exact Hgzf'|];
             split; [intros _; rewrite gzw_wz; exact HEc|]
         | _ =>
             split; [exact Henv|]; split; [apply frame_refl|]; split; [apply keeps_nil|];
             split; [exact Hf0|]; split; [intros Hc; exfalso; apply Hc; reflexivity|]
         end.
    all: lazymatch goal with
         | Ke : g_err _ mod _ = _ |- _ =>
             assert (Ee : g_err g = -4) by lia; rewrite Ee;
             exists 0x10669; split; [reflexivity| apply oom_bytes_u; exact Hmi]
         | Ke : g_err _ mod _ <> _ |- _ =>
             replace (g_err g =? Z_MEM_ERROR) with false
               by (symmetry; apply Z.eqb_neq; intros Ee; apply Ke; rewrite Ee; reflexivity);
             lazymatch goal with
             | Hpp : 0 < addr ?p < _ |- _ =>
                 exists (addr p); split; [reflexivity|];
                 first [ exact (gzf_msg_bytes_u _ _ _ _ _ _ Hgzf' Emsg)
                       | exact (gzf_msg_bytes_u _ _ _ _ _ _ Hf0 Emsg) ]
             | _ => exists 0x10368; split; [reflexivity| apply empty_bytes_u; exact Hmi]
             end
         end.
  - destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    zstep. try if_lit. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|]. split; [apply keeps_nil|].
    split; [split; [reflexivity| intros g' Eg; discriminate]|]. cbn.
    split; [intros HE0; destruct (HE HE0) as (_ & v & HEc); exists v; exact HEc| reflexivity].
Qed.

End LeafU.
