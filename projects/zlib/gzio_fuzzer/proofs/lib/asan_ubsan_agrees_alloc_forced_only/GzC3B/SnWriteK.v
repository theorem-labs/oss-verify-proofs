(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/F_sn_write.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 116 of its 253 lines of code are new or changed and 57 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzC3B/SnWriteK.v of this fuzz target, with its module paths changed. *)
                                                  
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import FX_lib F_memcpy F_fwritex R_m2s I_consts I_qck F_achk F_fwritex_fit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require F_sn_write.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* the tactic setup of GzFPA's A/F_sn_write, which is local to that file *)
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
Import ListNotations.
Local Ltac lia_ndx xz := first [ (repeat match goal with H : ?T |- _ => lazymatch T with context [xz] => fail | _ \/ _ => clear H end end); lia | lia ].
Open Scope Z_scope.
Open Scope bv_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Module DJK.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJK.
Local Ltac dj_prune := ltac2:(DJK.prune_reld1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
Local Ltac lia ::= lia3.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation mem := (word -> option byte).
Local Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Local Ltac fixK K := try (rewrite ?swrap32_small in K by lia); try (rewrite ?signed_of_Z in K by lia); try (rewrite ?Z.add_0_r in K).
Local Ltac brf K := if_cases K; zify_cond K; fixK K.
Local Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

Lemma zb_length_k : forall l, length (zb l) = length l.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma rw_CB_length_k : forall m A n (bs : list byte), rw_cells bsegs m A [CB n bs] -> length bs = n.
Proof. intros m A n bs [[[H _] _] _]. exact H. Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

(** after the flush: the destination holds the text's first k bytes and a NUL, the cookie has moved by k *)
Definition sn_write_post_k (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0)
    (Fp CK D n B bufp : Z) (o : list Z) (k : nat) (dn : nat) (junk : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 2304, bv_unsigned sp); (CK, CK + 16); (D, D + Z.of_nat dn); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' CK [C8 (Z_to_bv 64 (D + Z.of_nat k)); C8 (Z_to_bv 64 (n - Z.of_nat k))]
    /\ rw_cells bsegs m' D [CB dn (firstn k (zb o) ++ Z_to_bv 8 0 :: skipn (S k) junk)]
    /\ rw_cells bsegs m' (Fp + 40) [C8 (Z_to_bv 64 bufp)]
    /\ rw_cells bsegs m' (Fp + 56) [C8 (Z_to_bv 64 bufp)]
    /\ bytes_at bsegs m' B (zb o).

(** the text longer than the cookie's room n: the first n bytes, then the NUL at D + n *)
Lemma sn_write_spec_t : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (Fp CK D n B bufp : Z) (o : list Z) (dn : nat) (junk : list byte) (lo : Z),
  a0 = Z_to_bv 64 Fp -> a2 = Z_to_bv 64 0 ->
  rw_cells bsegs m (Fp + 40) [C8 (Z_to_bv 64 (B + zlength o))] ->
  rw_cells bsegs m (Fp + 56) [C8 (Z_to_bv 64 B)] ->
  rw_cells bsegs m (Fp + 88) [C8 (Z_to_bv 64 bufp)] ->
  rw_cells bsegs m (Fp + 152) [C8 (Z_to_bv 64 CK)] ->
  rw_cells bsegs m CK [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 n)] ->
  bytes_at bsegs m B (zb o) ->
  rw_cells bsegs m D [CB dn junk] -> (Z.to_nat n < dn)%nat -> (0 <= n < zlength o)%Z -> (0 <= bufp < 2^64)%Z -> (B + zlength o < 2^63)%Z ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2304)%Z -> (kHighShadowEnd + 8 <= lo)%Z -> (bv_unsigned sp < 2^63)%Z ->
  mem_inv bsegs m ->
  chkr m B (zlength o) -> chkr m D n -> ictx m ->
  (B + zlength o <= D \/ D + Z.of_nat dn <= B)%Z ->
  (CK + 16 <= D \/ D + Z.of_nat dn <= CK)%Z ->
  (Fp + 160 <= D \/ D + Z.of_nat dn <= Fp + 40)%Z ->
  (D + Z.of_nat dn <= lo \/ bv_unsigned sp <= D)%Z ->
  (bv_unsigned sp <= CK)%Z -> (bv_unsigned sp <= Fp)%Z -> (bv_unsigned sp <= B)%Z ->
  (CK + 16 <= Fp + 40 \/ Fp + 160 <= CK)%Z ->
  (B + zlength o <= CK \/ CK + 16 <= B)%Z -> (B + zlength o <= Fp + 40 \/ Fp + 160 <= B)%Z ->
  evt bsegs (sn_write_post_k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp CK D n B bufp o (Z.to_nat n) dn junk lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xc1510) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros -> -> WPOS WBASE BUF COOKIE CKC SRC DST ROOM Hn Hbufp BHI ST LO LOLO SPH MI CHB CHD IC D1 D2 D3 D4 S1 S2 S3 S4 S5 S6.
  unfold kHighShadowEnd in LOLO.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  pose proof (rw_cells_bound _ _ _ _ CKC) as CB_. cbn [cells_size csize Nat.add] in CB_.
  pose proof (rw_cells_bound _ _ _ _ COOKIE) as FB. cbn [cells_size csize Nat.add] in FB.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BB. pose proof (zb_length_k o) as LZ. rewrite LZ in BB. unfold zlength in *.
  pose proof (munch_refl [(bv_unsigned sp - 2304, bv_unsigned sp); (CK, CK + 16); (D, D + Z.of_nat dn); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m) as MU.
  pose proof (munch_refl [(bv_unsigned sp - 2304, bv_unsigned sp)]%Z m) as MUs. pose proof (wmono_refl bsegs m) as WMs.
  pose proof (wmono_refl bsegs m) as WM.
  pose_word_ranges.
  carve_frame 64%nat ST.
  zidle_begin sp 64%Z MUz WMz.
  do 8 zs.
  zidle_end MUz WMz.
  do 7 zs.
  zs. replace (B + Z.of_nat (length o) - B)%Z with (Z.of_nat (length o)) by lia.
  zs. zs.
  brf K1; [| exfalso; lia].
  (* k = c->n = n: the MIN took the cookie's room *)
  zs. zs. brf K2.
  - (* n = 0: nothing copied, the NUL at D *)
    clear MUs WMs. assert (N0 : n = 0%Z) by lia. subst n.
    zs. brf K3; [exfalso; lia|]. zs. zs. if_lit.
    pose proof (rw_CB_length_k _ _ _ _ DST) as LJ.
    pose proof (u8arr_of_rw_cells _ _ _ _ _ DST) as DA. clear DST.
    pose proof (u8arr_store_ok bsegs _ _ _ 0%Z (Z_to_bv 64 D) DA ltac:(rewrite LJ; lia) ltac:(f_equal; lia)) as SOK.
    zs. change (le1 (Z_to_bv 64 0)) with [Z_to_bv 8 0]. replace (Z_to_bv 64 D) with (wa (D + 0)) by (unfold wa; f_equal; lia).
    pose proof (u8arr_write bsegs _ _ _ 0%Z (Z_to_bv 8 0) DA ltac:(rewrite LJ; lia)) as DA2. clear DA. store_done.
    pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DST. rewrite upd_length, LJ in DST.
    zs. zs. zs. zs.
    do 9 zs.
    release_frame FR ST (bv_unsigned sp).
    apply evt_done. unfold sn_write_post_k. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; rewrite ?Z.add_0_r; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
    split. { change (Z.to_nat 0) with 0%nat. cbn [Z.of_nat]. rewrite Z.add_0_r, Z.sub_0_r.
             match goal with H : rw_cells _ _ CK _ |- _ => exact H end. }
    split. { change (Z.to_nat 0) with 0%nat. cbn [firstn app skipn].
             rewrite upd_firstn_skipn in DST by (rewrite LJ; lia). cbn [firstn app] in DST. exact DST. }
    split; [assumption|]. split; [assumption|]. assumption.
  - (* 0 < n < |o|: memcpy n bytes, then the NUL at D + n *)
    set (k := Z.to_nat n) in *.
    assert (EK : Z.of_nat k = n) by (unfold k; apply Z2Nat.id; lia).
    assert (KO : (k < length o)%nat) by lia.
    pose proof (rw_CB_length_k _ _ _ _ DST) as LJ.
    apply (rw_cells_split_CB bsegs _ _ [] dn _ [] [k; dn - k]%nat) in DST; [ | cbn; lia ].
    cbn [mk_CB_cells app] in DST.
    apply (proj1 (rw_cells_app bsegs _ _ [_] _)) in DST. destruct DST as [DSTa DSTb]. cbn [cells_size csize Nat.add] in DSTb. rewrite Nat.add_0_r in DSTb.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (SRCk : bytes_at bsegs mm B (firstn k (zb o)))
        by (pose proof SRC as S'; rewrite <- (firstn_skipn k (zb o)) in S'; apply (proj1 (bytes_at_app _ _ _ _ _)) in S';
            exact (proj1 S')) end.
    assert (LSk : length (firstn k (zb o)) = k) by (rewrite length_firstn, LZ; lia).
    zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (CHB1 : chkr mm B n)
        by (apply (chkr_munch _ m mm B _ (chkr_sub m B (Z.of_nat (length o)) B n CHB ltac:(lia) ltac:(lia) ltac:(lia)) MUs);
            intros xz Hxz; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia_ndx xz);
      assert (CHD1 : chkr mm D n)
        by (apply (chkr_munch _ m mm D _ CHD MUs); intros xz Hxz; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia_ndx xz);
      assert (IC1 : ictx mm) by (apply (ictx_munch _ m mm IC MUs WMs); intros xz Hxz; cbn [in_rl ICR outside] in Hxz |- *; lia_ndx xz) end.
    clear MUs WMs.
    eapply evt_cut.
    { eapply (imemcpy_callw RIP) with (src := firstn k (zb o)) (junk := firstn k junk) (lo := lo);
        rewrite ?unsigned_lit by lia;
        [ exact SRCk | exact LSk | exact DSTa | lia | lia
        | match goal with H : stk _ _ lo _ |- _ => exact H end | lia | unfold kHighShadowEnd; lia | lia | lia | lia
        | exact CHB1 | exact CHD1 | exact IC1 | exact MI ]. }
    cbv beta. intros ms' P. unfold memcpy_posti in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & DSTa' & SRC' & STc).
    rewrite ?unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call bsegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    try clear ST. rename STc into ST.
    replace (ret_pc (Z_to_bv 64 791916)) with (Z_to_bv 64 791916) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    zs. zs. zs. zs. zs. zs.
    zs. brf K3; [exfalso; lia|]. zs. zs. if_lit.
    pose proof (rw_CB_length_k _ _ _ _ DSTb) as LJb.
    pose proof (u8arr_of_rw_cells _ _ _ _ _ DSTb) as DA. clear DSTb.
    pose proof (u8arr_store_ok bsegs _ _ _ 0%Z (Z_to_bv 64 (D + Z.of_nat k)) DA ltac:(rewrite LJb; lia) ltac:(f_equal; lia)) as SOK.
    zs. change (le1 (Z_to_bv 64 0)) with [Z_to_bv 8 0].
    replace (Z_to_bv 64 (D + Z.of_nat k)) with (wa (D + Z.of_nat k + 0)) by (unfold wa; f_equal; lia).
    pose proof (u8arr_write bsegs _ _ _ 0%Z (Z_to_bv 8 0) DA ltac:(rewrite LJb; lia)) as DA2. clear DA. store_done.
    pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DSTb. rewrite upd_length, LJb in DSTb.
    (* the destination as one cell again, before the epilogue's stores *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (DSTa2 : rw_cells bsegs mm D [CB k (firstn k (zb o))]) by exact DSTa';
      assert (J : rw_cells bsegs mm D ([] ++ [CB k (firstn k (zb o));
                                             CB (dn - k) (upd (firstn (dn - k) (skipn k junk)) (Z.to_nat 0) (Z_to_bv 8 0))] ++ []))
        by (cbn [app]; apply (proj2 (rw_cells_app bsegs _ _ [_] _)); split; [exact DSTa2|];
            cbn [cells_size csize]; rewrite Nat.add_0_r; exact DSTb) end.
    apply rw_cells_merge in J; cbn [cells_size cells_bytes csize cbytes app] in J; rewrite app_nil_r in J.
    replace (k + (dn - k + 0))%nat with dn in J by lia.
    rewrite upd_firstn_skipn in J by (rewrite length_firstn, length_skipn, LJ; lia).
    change (Z.to_nat 0) with 0%nat in J. rewrite firstn_O, app_nil_l in J.
    rewrite (firstn_all2 (n := (dn - k)%nat) (skipn k junk)) in J by (rewrite length_skipn, LJ; lia).
    rewrite skipn_skipn in J. replace (1 + k)%nat with (S k) in J by lia.
    clear DSTb DA2 DSTa2.
    zs. zs. zs. zs.
    do 9 zs.
    release_frame FR ST (bv_unsigned sp).
    apply evt_done. unfold sn_write_post_k. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; rewrite ?Z.add_0_r; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    split. { rewrite EK. match goal with H : rw_cells _ _ CK _ |- _ => exact H end. }
    split; [exact J|].
    split; [assumption|]. split; [assumption|]. assumption.
Qed.

(** both cases: the destination gets k = min(|o|, n) bytes of the text, then the NUL *)
Lemma sn_write_spec_k : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (Fp CK D n B bufp : Z) (o : list Z) (dn : nat) (junk : list byte) (lo : Z),
  a0 = Z_to_bv 64 Fp -> a2 = Z_to_bv 64 0 ->
  rw_cells bsegs m (Fp + 40) [C8 (Z_to_bv 64 (B + zlength o))] ->
  rw_cells bsegs m (Fp + 56) [C8 (Z_to_bv 64 B)] ->
  rw_cells bsegs m (Fp + 88) [C8 (Z_to_bv 64 bufp)] ->
  rw_cells bsegs m (Fp + 152) [C8 (Z_to_bv 64 CK)] ->
  rw_cells bsegs m CK [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 n)] ->
  bytes_at bsegs m B (zb o) ->
  rw_cells bsegs m D [CB dn junk] -> (Z.to_nat (Z.min (zlength o) n) < dn)%nat -> (0 <= n < 2^63)%Z ->
  (0 <= bufp < 2^64)%Z -> (B + zlength o < 2^63)%Z ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2304)%Z -> (kHighShadowEnd + 8 <= lo)%Z -> (bv_unsigned sp < 2^63)%Z ->
  mem_inv bsegs m ->
  chkr m B (zlength o) -> chkr m D (Z.min (zlength o) n) -> ictx m ->
  (B + zlength o <= D \/ D + Z.of_nat dn <= B)%Z ->
  (CK + 16 <= D \/ D + Z.of_nat dn <= CK)%Z ->
  (Fp + 160 <= D \/ D + Z.of_nat dn <= Fp + 40)%Z ->
  (D + Z.of_nat dn <= lo \/ bv_unsigned sp <= D)%Z ->
  (bv_unsigned sp <= CK)%Z -> (bv_unsigned sp <= Fp)%Z -> (bv_unsigned sp <= B)%Z ->
  (CK + 16 <= Fp + 40 \/ Fp + 160 <= CK)%Z ->
  (B + zlength o <= CK \/ CK + 16 <= B)%Z -> (B + zlength o <= Fp + 40 \/ Fp + 160 <= B)%Z ->
  evt bsegs (sn_write_post_k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp CK D n B bufp o
               (Z.to_nat (Z.min (zlength o) n)) dn junk lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xc1510) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros E0 E2 WPOS WBASE BUF COOKIE CKC SRC DST ROOM Hn Hbufp BHI ST LO LOLO SPH MI CHB CHD IC
    D1 D2 D3 D4 S1 S2 S3 S4 S5 S6.
  assert (L0 : (0 <= zlength o)%Z) by (unfold zlength; lia).
  destruct (Z.le_gt_cases (zlength o) n) as [FIT|TRUNC].
  - rewrite (Z.min_l _ _ FIT) in *.
    eapply evt_mono.
    { eapply (F_sn_write.sn_write_spec RIP); first [ eassumption | (unfold zlength in *; lia) ]. }
    cbv beta. intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI'
                          & ST' & CK' & DST' & F40 & F56 & SRC').
    assert (KL : Z.to_nat (zlength o) = length o) by (unfold zlength; apply Nat2Z.id).
    exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m'.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
    split. { rewrite KL. exact CK'. }
    split. { rewrite KL, firstn_all2 by (rewrite zb_length_k; lia). exact DST'. }
    split; [exact F40|]. split; [exact F56 | exact SRC'].
  - rewrite (Z.min_r (zlength o) n) in * by lia.
    apply (sn_write_spec_t ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             Fp CK D n B bufp o dn junk lo); first [ eassumption | lia ].
Qed.

End WithRIP.
