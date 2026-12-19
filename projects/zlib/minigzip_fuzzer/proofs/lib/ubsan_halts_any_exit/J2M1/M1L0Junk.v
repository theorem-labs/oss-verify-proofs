(** * J2M1.M1L0Junk — level 0's start at the JUNK entry (            , 2026-11-03; TL 09:32Z item 2 and 09:36Z
      item 2: G2 (b) at level 0, in        's M1Junk shape; pc-inflate reviews YES / NO by file)

    [RtGzK.setD_junkk k s0] is defl_new's state [s0] with malloc's junk (window, prev, match_start, prev_match and
    the tree fields init_block leaves).  At level 0:
    - [m1_start0_junk : sess_start_junk m1_inv0 m1_l0_b true]: pc-inflate's M1L0Start.m1_start0 at the junk state,
      with RtGzK's [dsinv_init_k] in place of SwInit's [dsinv_init];
    - [m2_start0_junk : sess_start_junk m2_inv0 m1_l0_b true]: M2L0Keep.m2_start0 likewise (DfSnap from RtGzK's
      [treeinv_init_k] / [statzero_init_k]);
    - [m1_face_junk_l0 : rt_sess_face_junk_cls m1_l0_b true m1_op] (M1L0Run's keep, M1End's end), and so        's
      whole junk face [m1_face_junk_whole : M1_face_junk].
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees StreamPos CresChain CbFold DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  DeclIface ZRepro SwWin SwFill SwTally SwChain SwLm SwInv SwInit SwEv SwStep SwDrain SwPend
  ZRTreeState ZREvSnap DfArm RtSession RtGzJ RtGzK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import
  M1Session M1Start M1End M1ClsHR M1L0Session M1L0Run M1Junk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2L0Session M2L0View.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Theorem m1_start0_junk : sess_start_junk m1_inv0 m1_l0_b true.
Proof.
  intros level wbits strategy t0 k Hcls Hw Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hnew].
  injection Hnew as <-.
  destruct (m1_init2 level wbits strategy g Hw Eg) as (-> & Hlv & Hst).
  unfold m1_l0_b in Hcls. apply Z.eqb_eq in Hcls.
  set (g := defl_geom_wrap (m1_wrap wbits) (zdefl_level level) 15 8 strategy).
  assert (Wg : dg_wrap g = m1_wrap wbits) by reflexivity.
  assert (Lg : dg_level g = 0)
    by (unfold g; cbn [dg_level defl_geom_wrap]; rewrite m1_zdefl_idem; exact Hcls).
  split; [exact Hw|]. left. unfold m1_init0. rewrite Wg.
  set (s := setD_junkk k (deflate_reset g (m1_wrap wbits))).
  assert (D : DsInv g (m1_wrap wbits) 0 (fun _ => False) [] s).
  { apply (dsinv_init_k g 15 15 (m1_wrap wbits) k [] s (m1_geom2 _ _ _)).
    all: first [ reflexivity
               | (vm_compute; reflexivity)
               | (destruct Hw as [-> | ->]; split; intros H; vm_compute in H; try discriminate H; vm_compute;
                  reflexivity)
               | constructor ]. }
  split; [destruct Hw as [-> | ->]; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact (di_win _ _ _ _ _ _ D)|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact (di_ck _ _ _ _ _ _ D)|].
  change (d_cfg s) with g.
  split; [apply m1_geom2|]. split; [exact Lg|].
  split; [reflexivity|]. split; reflexivity.
Qed.

Theorem m2_start0_junk : sess_start_junk m2_inv0 m1_l0_b true.
Proof.
  intros level wbits strategy t0 k Hcls Hw Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hnew].
  injection Hnew as <-.
  destruct (m1_init2 level wbits strategy g Hw Eg) as (-> & Hlv & Hst).
  unfold m1_l0_b in Hcls. apply Z.eqb_eq in Hcls.
  set (g := defl_geom_wrap (m1_wrap wbits) (zdefl_level level) 15 8 strategy).
  assert (Wg : dg_wrap g = m1_wrap wbits) by reflexivity.
  assert (Lg : dg_level g = 0)
    by (unfold g; cbn [dg_level defl_geom_wrap]; rewrite m1_zdefl_idem; exact Hcls).
  split; [exact Hw|]. left. rewrite Wg.
  set (s := setD_junkk k (deflate_reset g (m1_wrap wbits))).
  assert (D : DsInv g (m1_wrap wbits) 0 (fun _ => False) [] s).
  { apply (dsinv_init_k g 15 15 (m1_wrap wbits) k [] s (m1_geom2 _ _ _)).
    all: first [ reflexivity
               | (vm_compute; reflexivity)
               | (destruct Hw as [-> | ->]; split; intros H; vm_compute in H; try discriminate H; vm_compute;
                  reflexivity)
               | constructor ]. }
  assert (Lg' : dg_level (d_cfg s) = 0) by exact Lg.
  split.
  { unfold m1_init0.
    split; [destruct Hw as [-> | ->]; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact (di_win _ _ _ _ _ _ D)|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact (di_ck _ _ _ _ _ _ D)|].
    change (d_cfg s) with g.
    split; [apply m1_geom2|]. split; [exact Lg|].
    split; [reflexivity|]. split; reflexivity. }
  split.
  { rewrite (l0_view_eq _ Lg').
    apply (dsinv_init_k g 15 15 (m1_wrap wbits) k []); try exact (m1_geom2 _ _ _).
    all: first [ reflexivity
               | (vm_compute; reflexivity)
               | (destruct Hw as [-> | ->]; split; intros H; vm_compute in H; try discriminate H; vm_compute;
                  reflexivity)
               | constructor ]. }
  split; [split; [cbn; lia | intros p F; destruct F]|].
  split; [exact (conj (treeinv_init_k k) (statzero_init_k k)) | reflexivity].
Qed.

(** M1_face from the junk entry at level 0, and so        's whole junk face. *)
Theorem m1_face_junk_l0 : rt_sess_face_junk_cls m1_l0_b true m1_op.
Proof. exact (sess_face_junk m1_op m1_inv0 m1_ended m1_l0_b true m1_start0_junk m1_keep0 m1_end). Qed.

Theorem m1_face_junk_whole : M1_face_junk.
Proof. exact (m1_face_junk_all m1_face_junk_l0). Qed.
