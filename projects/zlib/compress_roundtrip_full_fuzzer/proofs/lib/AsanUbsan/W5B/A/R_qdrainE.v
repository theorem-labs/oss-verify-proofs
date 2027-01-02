(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/R_qdrainE.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (the widening, free half): the drain's recycle after a Transfer into an EMPTY
   global queue.  Header (Requires, Local tactics)                        lines 6-121. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Walk ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocKit_AB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_asan_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_quar_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qput.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_deallocate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qdrain.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope bv_scope.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
Notation mem := (word -> option byte).
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).

Module DJR.
  Import Ltac2.
  Ltac2 is_hidden (t : constr) : constr option := lazy_match! t with sf_hide ?p => Some p | _ => None end.
  Ltac2 unhide_rel () : unit :=
    let gv := SF2.vars_of [] (Control.goal ()) in
    let rm := List.map_filter (fun h => let (id, body, ty) := h in
      match body with
      | Some _ => None
      | None =>
          match is_hidden ty with
          | Some p => if SF2.meets (SF2.vars_of [] p) gv
                      then (let c := Control.hyp id in ltac1:(c |- unfold sf_hide in c) (Ltac1.of_constr c); None)
                      else Some id
          | None => None
          end
      end) (Control.hyps ()) in
    match rm with [] => () | _ :: _ => Std.clear rm end.
  Ltac2 unhide_rel1 () : unit := Control.enter unhide_rel.
End DJR.
Local Ltac dj_unhide_rel := ltac2:(DJR.unhide_rel1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | dj_unhide_rel; Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].

(**                         (the widening, free half): Drain when the GLOBAL queue is EMPTY and the transferred local
    cache alone exceeds max_size.  With quarantine entries up to 2^28 (= max_size; Put sends larger chunks straight to
    Recycle), one entry can push the local cache past max_size while the global queue is empty: Transfer takes the
    `*this = *l` path (qdrain_ret_empty_spec's prefix) and the size check then goes to Recycle (qdrain_rec_app_spec's
    tail).  Same instructions as those two specs, combined. *)
Lemma qdrain_rec_empty_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (Q SB cache stack lo : Z) (tl : list batch),
  tl <> [] -> qcache_rep m QG [] -> qcache_rep m Q tl -> qwf SB tl ->
  (0x10000000 < qbytes tl < 2^56)%Z ->
  q_lock m 0 0 -> rw_cells asegs m q_max [C8 (Z_to_bv 64 0x10000000); C8 (Z_to_bv 64 0xE666661)] ->
  (0 < Q)%Z -> (Q + 32 <= 0x10000 \/ 0x5ff000 <= Q)%Z -> (Q + 32 <= r24 SB \/ r24 SB + 2^32 <= Q)%Z -> (0 < SB)%Z ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 48)%Z -> (Q + 32 <= lo)%Z -> (r24 SB + 2^32 <= lo)%Z ->
  (bv_unsigned sp <= 2^47)%Z ->
  mem_inv asegs m ->
  evt asegs (qdrain_rec_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               [(q_lockw, q_lockw + 4); (QG, QG + 32); (Q, Q + 32); (bv_unsigned sp - 48, bv_unsigned sp)]%Z
               Q cache stack tl lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 QUAR) (Z_to_bv 64 Q) (Z_to_bv 64 cache) (Z_to_bv 64 stack) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 qdrain_entry) fc None m (seg_rom asegs)).
Proof.
  intros until tl. intros Hne QRG QRT WF HBY LK QM HQ0 HQ HQS HSB ST HLO HQl HRl HSP MI.
  pose proof (qbytes_ge _ _ WF) as QGE.
  apply (proj1 (qcache_rep_iff _ _ _)) in QRG. destruct QRG as (QHG & _). cbn [length qfirst qlast qbytes map last fold_right] in QHG.
  apply (proj1 (qcache_rep_iff _ _ _)) in QRT. destruct QRT as (QHT & QCT). apply box in QCT.
  unfold q_lock, qdrain_entry, kHighShadowEnd, r24 in *.
  assert (RNT1 : (1 <= Z.of_nat (length tl))%Z) by (destruct tl as [|x tl']; [congruence| cbn [length]; lia]).
  assert (RNT2 : (Z.of_nat (length tl) < 2^50)%Z) by lia.
  assert (RBT : (8192 <= qbytes tl)%Z) by lia. clear QGE.
  remember (Z.of_nat (length tl)) as NT eqn:ENT.
  remember (qfirst tl) as FT eqn:EFT. remember (qlast tl) as LT eqn:ELT. remember (qbytes tl) as BT eqn:EBT.
  move QHG at bottom. move LK at bottom. move QM at bottom.
  pose proof (munch_refl [(814728, 814728 + 4); (814736, 814736 + 32); (Q, Q + 32); (bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 48%nat ST.
  zhide.
  zidle_begin sp 48%Z MUz WMz.
  do 6 zstep.
  zidle_end MUz WMz.
  do 4 zstep.
  apply (hdr3_to_c4 _ _ 0 0 []) in LK; [| lia| lia]. change (0 + 256 * 0)%Z with 0%Z in LK.
  assert (AMO : amo_aligned AW (Z_to_bv 64 814728) = true) by (vm_compute; reflexivity).
  amo_step AMO. rewrite (sx32_small_A 0) by lia.
  do 4 zstep. fold_reg 6%Z.
  amo_step AMO; try fix_lit_store.
  zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. ifF.
  zstep. zstep. first [ifT| dIf_closed].
  do 6 zstep.
  zstep; fix_lit_store. zstep; fix_lit_store. zstep; fix_lit_store.
  do 4 zstep. zstep; fix_lit_store. zstep.
  lazymatch goal with H : rw_cells asegs _ 814728 [C4 _] |- _ =>
    change (Z_to_bv 64 1) with (Z_to_bv 64 (1 + 256 * 0)) in H; apply (c4_to_hdr3 _ _ 1 0 []) in H; [| lia| lia] end.
  zstep; fix_lit_store.
  zstep. zstep. zstep. ifF.
  do 8 zstep.
  lazymatch goal with H : rw_cells asegs _ 814728 [C1 _; C1 _; C2 _] |- _ =>
    apply (hdr3_to_c4 _ _ 0 0 []) in H; [change (0 + 256 * 0)%Z with 0%Z in H| lia| lia] end.
  amo_step AMO. rewrite (sx32_small_A 0) by lia.
  do 4 zstep. fold_reg 5%Z.
  amo_step AMO; try fix_lit_store.
  zstep. ifF.
  do 2 zstep. fold_reg 11%Z. zstep. first [ifT| dIf_closed].
  lazymatch goal with H : rw_cells asegs _ 814728 [C4 _] |- _ =>
    change (Z_to_bv 64 256) with (Z_to_bv 64 (0 + 256 * 1)) in H; apply (c4_to_hdr3 _ _ 0 1 []) in H; [| lia| lia] end.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with H : stk asegs mm _ _ |- _ => release_frame FR H (bv_unsigned sp) end end.
  zstep.
  apply evt_done. unfold qdrain_rec_post, q_lock, qrecycle_entry.
  do 12 eexists. split; [reflexivity|].
  split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|].
  split; [eassumption|]. split; [eassumption|].
  split; [| split; [| split; [eassumption| eassumption]]].
  - apply (proj2 (qcache_rep_iff _ _ _)). rewrite <- ENT, <- EFT, <- ELT, <- EBT. split.
    + replace BT with (0 + BT)%Z at 4 by lia. eassumption.
    + apply (proj2 (qchain_to_0 _ _)).
      lazymatch goal with |- qchain_to ?mm _ _ =>
        apply (qchain_to_frame _ m mm _ _ (proj1 (qchain_to_0 _ _) (unbox _ QCT)) MU WM) end.
      pose proof (qwf_region _ _ WF) as RG. apply Forall_forall. intros e He.
      pose proof (proj1 (Forall_forall _ _) RG e He) as (E1 & E2). unfold r24 in E1, E2.
      cbn [disjoint_from]. repeat split; lia.
  - apply (proj2 (qcache_rep_iff _ _ _)). cbn [length qfirst qlast qbytes map last fold_right Z.of_nat]. split; [| exact I].
    eassumption.
Qed.
