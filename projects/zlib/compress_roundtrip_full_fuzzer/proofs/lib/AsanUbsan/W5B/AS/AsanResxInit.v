(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*          (               )                       's D17b/AS/AsanResxInit (md5         ) on the round trip's
   W5B/AS family: the imports and APC.TOPMAX -> APC.ATOPMAX (the same number) only. *)
(*            (               ),           , own work.  The #2049 launch's extra reserved entries at the initial
   model, in the form the ASan plan invariant's new fields read (D17b/AS/AsanPlanSound, edition ps1: [co_res] =
   the image's reservations ++ rx with [resx_ok] entries, at most [RESX_N] of at most [RESX_BYTES]; [co_vdso]).
   rx is the vdso/vvar pair [State.init_reserved] appends ([State.vm_reserved_init_model]).  For the start-up
   proof (MainEntry / AsanInit), which builds the first [cs_ok]; [co_mres] holds there because no mapping exists,
   and [co_totsz] takes the RESX_BYTES slack this lemma's size bound pays for. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanCore
  AsanUbsan.W5B.AS.AsanPlanSound.
Import ListNotations.
Open Scope Z_scope.
(* the page-alignment goals below are [mod 4096] facts: let lia read the Euclidean division *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma resx_u64 : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. lia. Qed.

Lemma resx_init : forall reserved brk0 mbase sp lim inp,
  APC.MBASE_MIN <= bv_unsigned mbase ->
  APC.CEIL + 0x800000 <= bv_unsigned sp <= APC.ATOPMAX + 0x800000 ->
  let m0 := init_model reserved brk0 mbase sp lim inp in
  let rx := vdso_reserved (in_kernel inp) (vdso_top (m_vmmaps m0)) in
  vm_reserved (m_vmmaps m0) = reserved ++ rx
  /\ Forall APS.resx_ok rx /\ (length rx <= APC.RESX_N)%nat /\ APS.sum_sizes rx <= APC.RESX_BYTES
  /\ incl (vdso_reserved (m_kernel m0) (vdso_top (m_vmmaps m0))) (vm_reserved (m_vmmaps m0)).
Proof.
  intros reserved brk0 mbase sp lim inp Hmb Hsp m0 rx.
  pose proof (vdso_top_init_model reserved brk0 mbase sp lim inp) as Htop. fold m0 in Htop.
  set (top := vdso_top (m_vmmaps m0)) in *.
  assert (Tal : top mod 4096 = 0).
  { rewrite Htop. unfold page_round_down_Z, page_size. apply Z_mod_mult. }
  assert (Tlo : APC.MBASE_MIN <= top).
  { rewrite Htop.
    replace APC.MBASE_MIN with (page_round_down_Z APC.MBASE_MIN)
      by (unfold page_round_down_Z, page_size, APC.MBASE_MIN; reflexivity).
    apply page_round_down_Z_mono. unfold stack_max_size, APC.CEIL, APC.ATOPMAX, APC.MBASE_MIN in *. lia. }
  assert (Thi : top <= APC.ATOPMAX).
  { rewrite Htop.
    pose proof (page_round_down_Z_le (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size))) as L.
    unfold stack_max_size, APC.ATOPMAX in *. lia. }
  pose proof (vdso_len_bounds (in_kernel inp)) as VL. pose proof (vdso_len_page (in_kernel inp)) as VP.
  pose proof (vdso_text_pages_pos (in_kernel inp)) as TP1. pose proof (vdso_text_pages_le (in_kernel inp)) as TP2.
  assert (VLd : vdso_len (in_kernel inp) = (vdso_vvar_pages + vdso_text_pages (in_kernel inp)) * page_size)
    by reflexivity.
  set (L := vdso_len (in_kernel inp)) in *. set (t := vdso_text_pages (in_kernel inp)) in *.
  assert (Erx : rx = [ (Z_to_bv 64 (top - L), Z_to_bv 64 (vdso_vvar_pages * page_size));
                       (Z_to_bv 64 (top - L + vdso_vvar_pages * page_size), Z_to_bv 64 (t * page_size)) ]).
  { unfold rx, vdso_reserved. fold top L t. cbv zeta.
    rewrite (proj2 (Z.ltb_ge _ _)) by (unfold page_size, APC.MBASE_MIN in *; lia). reflexivity. }
  unfold vdso_vvar_pages, page_size, APC.MBASE_MIN, APC.ATOPMAX in *.
  split; [apply vm_reserved_init_model|].
  split; [|split; [|split]].
  - rewrite Erx. apply Forall_forall. intros iv Hin. destruct Hin as [<-|[<-|[]]];
      unfold APS.resx_ok, APC.VDLO, APC.MBASE_MIN, APC.RESX_BYTES, APC.ATOPMAX; cbn [fst snd];
      rewrite ?resx_u64 by lia; lia.
  - rewrite Erx. cbn [length]. unfold APC.RESX_N. lia.
  - rewrite Erx. cbn [APS.sum_sizes snd]. rewrite ?resx_u64 by lia. unfold APC.RESX_BYTES. lia.
  - change (m_kernel m0) with (in_kernel inp).
    pose proof (vm_reserved_init_model reserved brk0 mbase sp lim inp) as E. fold m0 in E. rewrite E.
    apply incl_appr, incl_refl.
Qed.
