(*                         (        R3.4,     ; sites/au/A_frame_hdrF_spec_r2.TAKEN; piece             ; BYTECMP dsl_frame_hdr
   EQUAL 78/78 to the 11-15 ASan+UBSan build -> port by relabelling): the PROOF of the AU site                                        
   (            ,         ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_frame_hdrF_spec_r2_proof. Route: the
   11-15       Both DUA/Sp/A_frame_hdrF.v (Section FHA: Ltacs fpre / ftailB, Lemma A_frame_hdrF_spec, its proof l.119-255), by
                                 with renames only: Both.DUA.{AddrA, DAImg, ShadowA, LayoutA} -> DUAU.{AddrAU, DAUImg, Tr2.ShadowA,
   Tr2.LayoutA}; U_frame_hdr's hbyte / frame_hdr_fun / hdr_raw / hdr_pc / hdr_fe / hdr_post_vmc -> the r2 DU site's _r2 names;
   U_fetch's fetch_val / fetch_pc -> sites/au/dsl_fetch_specA_r2's fetch_val_r2 / fetch_pc_r2; the callee A_fetchFW.dsl_fetch_specA
   -> the Section Hypothesis dsl_fetch_specA_r2 (sites/au, PROVED d9e1347a).     local copies:          's helpers
   (sites/au/dsl_flag_specA_r2_proof.v l.29-162), 11-15 Both ShadowKitA.rw_cells_munch, 11-15 U_frame_hdr hbyte_range /
   fetch_val_hbyte / fetch_pc_hbyte' (over the r2 names). Symbol + offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_frame_hdr_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import dsl_fetch_specA_r2 A_frame_hdrF_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint walk kit (re-exports LibA/StepF) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** RULING     local copies (         's, sites/au/dsl_flag_specA_r2_proof.v l.29-162; switch to their AU twins when built) *)

(** 11-15 Both DUA/A_u16.v:39-50 zeros_nth, Ltac shz_rd *)

Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.
Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

(** 11-15 pkg D17b/DU/Sp/H_flag.v:52 (statement; proof written here) *)

Lemma srliw1_small : forall a, 0 <= a < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 a) 1) = Z.shiftr a 1.
Proof.
  intros a Ha. replace (bv_wrap 32 a) with a.
  2:{ unfold bv_wrap, bv_modulus. rewrite Z.mod_small; [reflexivity| cbn; lia]. }
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.swrap32_id. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  split; [assert (0 <= a / 2) by (apply Z.div_pos; lia); lia| apply Z.div_lt_upper_bound; lia].
Qed.

(** 11-15 Both DUA/Sp/ShadowKitA.v bytes_at_munch (its Section over segs) *)

Section BAM.
  Variable segs : list Segment.
Lemma bytes_at_munch : forall W m m' A bs,
  bytes_at segs m A bs -> munch W m m' ->
  (forall i, (i < length bs)%nat -> outside W (A + Z.of_nat i)) ->
  bytes_at segs m' A bs.
Proof.
  intros W m m' A bs (H0 & H1 & H) HM HO. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  assert (E : m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))).
  { apply HM. rewrite wa_unsigned by lia. apply HO. exact Hi. }
  rewrite E. reflexivity.
Qed.
End BAM.

(** 11-15 Both DUA/Sp/A_u32.v shz0_munch / shz_munch *)

Lemma shz0_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 segs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW H MU. unfold shz0, u8ro in *.
  eapply bytes_at_munch; [exact H| exact MU|].
  intros i Hi. rewrite repeat_length in Hi. apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

Lemma shz_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz segs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW (r & LAST & H) MU. exists r. split; [exact LAST|]. unfold u8ro in *.
  eapply bytes_at_munch; [exact H| exact MU|].
  intros i Hi. unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

(** 11-15 Both DUA/Sp/A_flag.v: the shadow-address helpers *)

(* the partial-granule check (x & 7) < k, as blt sees it, from ShadowA.addr_ok *)
Lemma lts_land7 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8)) = x mod 8)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

(* lb of a shadow byte k (0 <= k < 128) leaves k *)
Lemma sxb_small : forall k, 0 <= k < 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 -> Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(* a shadow address [Z.shiftr (x + c) 3] for a literal field offset c, as V's aligned granule base plus c / 8 *)
Ltac shr3_lit x c :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity).

(* the shadow address of V's field at literal offset c, as V's shadow base SV (an atom, ESV : id (SV = ...)) plus c / 8 *)
Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  shr3_lit x c;
  replace (Z.shiftr x 3 + k + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) with (SV + k) by (unfold id in ESV; lia).

(* the shadow facts at the end of a read helper's walk, back in the statement's form (the post's last three conjuncts) *)
Ltac shfin GOT SHV N81 SZV ESV r LAST SZU EPB :=
  split; [split; [exact GOT| exact SHV]|];
  split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE; rewrite N81; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of; unfold id in ESV; rewrite <- ESV; exact SZV|];
  exists r; split; [exact LAST| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU].

(* granule offset 0: the read facts' [B + 0] as the load's [B] *)
Ltac fix0 := repeat match goal with H : context [?b + 0] |- _ => rewrite Z.add_0_r in H end.

(* the read fact for V's shadow byte at granule k (V's 81 shadow bytes are zero) *)
Ltac vsh_rd SZV k :=
  lazymatch type of SZV with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (B + k)) SZV
                  (nth_error_repeat (Z_to_bv 8 0) n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

(** 11-15 Both DUA/Sp/A_flagW.v: vshz_rd *)

(* the read fact for V's shadow byte at granule k, at the walk's CURRENT memory: V's 81 shadow bytes are zero there
   because they were at the entry (SZV0, the statement's form) and no write so far touched the shadow band (MU, BAND);
   the base as the atom SV (ESV), the form the walk's loads and V's shadow footprint use *)
Ltac vshz_rd SZV0 MU BAND N81 ESV vA k :=
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mx _) =>
    let H := fresh "SZc" in
    assert (H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU]);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 in H; rewrite N81 in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of in H;
    let E := fresh "E" in
    pose proof ESV as E; unfold id in E; rewrite <- E in H; clear E;
    shz_rd H k; clear H
  end.


(** 11-15 Both DUA/Sp/ShadowKitA.v l.105-122 (its Section over segs) *)
Section RWC.
  Variable segs : list Segment.
(* cells survive a run of writes confined to W (Lib/Frame.munch) when they lie outside W *)
Lemma rw_cells_munch : forall W m m' A cs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m A cs -> munch W m m' ->
  (forall x, A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> outside W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m' A cs.
Proof.
  intros W m m' A cs ((WF & BA) & WR) HM HO. split; [split; [exact WF|]|].
  - eapply bytes_at_munch; [exact BA| exact HM|]. intros i Hi.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs WF) in Hi. apply HO.
    pose proof (proj1 (proj2 BA)) as BL.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs WF) in BL. lia.
  - destruct WR as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
    intros i Hi. specialize (W2 i Hi). unfold wview in *.
    assert (E : m' (wa (A + i)) = m (wa (A + i))).
    { apply HM. rewrite wa_unsigned by lia. apply HO. lia. }
    rewrite E. exact W2.
Qed.
End RWC.

(** 11-15       D17b/DU/Sp/U_frame_hdr.v l.45-51 and l.82-85, over the r2 names *)
Lemma hbyte_range : forall pl payload pc, 0 <= pc <= pl ->
  0 <= fst (hbyte_r2 pl payload pc) < 256 /\ pc <= snd (hbyte_r2 pl payload pc) <= pl.
Proof.
  intros pl payload pc H. unfold hbyte_r2. destruct (Z.ltb_spec pc pl); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.
Lemma fetch_val_hbyte : forall v payload, fetch_val_r2 v payload = fst (hbyte_r2 (mv_prog_len v) payload (mv_pc v)).
Proof. intros v payload. unfold fetch_val_r2, hbyte_r2. destruct (mv_pc v <? mv_prog_len v); reflexivity. Qed.
Lemma fetch_pc_hbyte' : forall v payload, fetch_pc_r2 v = snd (hbyte_r2 (mv_prog_len v) payload (mv_pc v)).
Proof. intros v payload. unfold fetch_pc_r2, hbyte_r2. destruct (mv_pc v <? mv_prog_len v); reflexivity. Qed.

Section FHAr2.
  Context {rc : runConstT}.
  (** the callee: sites/au/dsl_fetch_specA_r2 (11-15 Both DUA/Sp/A_fetchFW.dsl_fetch_specA) *)
  Hypothesis dsl_fetch_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_fetch_specA_r2.dsl_fetch_specA_r2_stmt.

  (* the precondition of dsl_fetch at a later pc of the same program (U_frame_hdr's closer) *)
  Local Ltac fpre PRE :=
    let A1 := fresh "A" in let A2 := fresh "A" in let A3 := fresh "A" in let A4 := fresh "A" in
    let A5 := fresh "A" in let A6 := fresh "A" in let A7 := fresh "A" in let A8 := fresh "A" in
    destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8);
    split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|];
    cbn; unfold VSIZE; repeat split; try assumption; lia.

  (* the tail from +0xa0: a0 = flen FL, s2 = raw, V.pc = PF (the VAT fact Vc, V's shadow SZVc in the statement form,
     both at the current memory); frame_end := (FL <= pl - PF ? PF + FL : pl); the epilogue; the post *)
  Local Ltac ftailB vA v payload SV ESV N81 Vc SZVc PBc STc MIc SHFIN MU WM FR sp FL PF RAWEQ VATEQ :=
    let SZVu := fresh "SZVu" in
    pose proof SZVc as SZVu; unfold shz0, VSIZE in SZVu; rewrite N81 in SZVu; unfold shadow_of in SZVu;
    replace (Z.shiftr vA 3 + SHB) with SV in SZVu by (unfold id in ESV; lia);
    vat_open Vc;
    (* +0xa0 add a1,s0,8 ; srl a2,a1,3 ; add a2,a2,s4 ; lbu a2 shadow(V+8) ; bnez *)
    zstep; zstep; zstep; vsh vA 8 SV ESV; shz_rd SZVu 1; zstep; zstep; if_false;
    (* +0xb4 lbu a2,(s5) shadow(V+16) ; bnez *)
    shz_rd SZVu 2; zstep; zstep; if_false;
    (* +0xbc ld a3,(s1) [pc] ; ld a2,(a1) [prog_len] ; sub a4,a2,a3 ; add a1,s0,32 ; bltu a4,a0 *)
    zstep; zstep; zstep; zstep; zstep;
    let LEf := fresh "LEf" in let Kf := fresh "Kf" in
    destruct (Z.leb_spec FL (mv_prog_len v - PF)) as [LEf|LEf];
    [ first [brF_f Kf; try clear Kf| if_false]; zstep          (* +0xd0 add a2,a3,a0 *)
    | first [brF_t Kf; try clear Kf| if_true] ];
    (* +0xd4 srl a0,a1,3 ; add a0,a0,s4 ; lbu a0 shadow(V+32) ; bnez *)
    zstep; zstep; vsh vA 32 SV ESV; shz_rd SZVu 4; zstep; zstep; if_false;
    (* +0xe4 sd a2,(a1) [frame_end] ; mv a0,s2 *)
    zstep; zstep;
    (* +0xec ld ra ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; ld s4 ; ld s5 ; add sp,64 ; ret *)
    zstep; zstep; zstep; zstep; zstep; zstep; zstep; release_frame FR STc sp; zstep; zstep;
    apply evtF_done; unfold A_frame_hdr_postA, VSIZE; do 6 eexists;
    (split; [RAWEQ|]);
    (split; [exact MU|]); (split; [exact WM|]); (split; [exact MIc|]);
    (split; [VATEQ; vat_close; exact Vc|]);
    (split; [exact PBc|]); (split; [exact STc|]);
    (* the shadow conjuncts, from the entry's facts and the whole run's writes (SHFIN, proved before the walk) *)
    exact (SHFIN _ MU).

  Theorem A_frame_hdrF_spec_r2_proof : A_frame_hdrF_spec_r2_stmt.
  Proof.
    unfold A_frame_hdrF_spec_r2_stmt.
    intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV0 SZP0 RV RP VIM FSTK FIMG FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_op_off v WF) as Rof. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rof, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    (* the whole run's writes: V's pc, op_off and frame_end, and the stack below sp (this frame's 64 and dsl_fetch's 16) *)
    pose proof (munch_refl [(vA + 16, vA + 40); (sp - 80, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 40); (sp - 80, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (IMGW : forall x, AddrAU.img_lo <= x < AddrAU.img_hi -> outside [(vA + 16, vA + 40); (sp - 80, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    (* the post's three shadow conjuncts at any memory the run's writes lead to, from the entry's facts *)
    assert (SHFIN : forall mf : word -> option byte, munch [(vA + 16, vA + 40); (sp - 80, sp)] m mf ->
              shbase_ok psegs mf /\ shz0 psegs mf vA 648 /\ shz0 psegs mf (mv_prog v) (mv_prog_len v)).
    { intros mf MUf. split; [split|split].
      - eapply rw_cells_munch; [exact GOT| exact MUf|]. intros x Hx. apply IMGW.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT in Hx. cbn in Hx. lia.
      - eapply rw_cells_munch; [exact SHV| exact MUf|]. intros x Hx. apply IMGW.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in Hx. cbn in Hx. lia.
      - eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MUf].
      - eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZP0| exact MUf]. }
    (* V's shadow for the inline checks (the laid A_u8FW's preamble) *)
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV0 as SZV. unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    (* the footprint of V's shadow twice: FVS0 in the statement's form (dsl_fetch's premise), FVS in the inline
       checks' form *)
    pose proof FVS as FVS0.
    rewrite N81 in FVS. unfold shadow_of in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVV : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr vA 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity. clearbody SV.
    vat_open V.
    unfold A_DSL_FRAME_HDR_r2.
    (* +0x00 add sp,-64 ; sd ra ; sd s0 ; sd s1 ; sd s2 ; sd s3 ; sd s4 ; sd s5 *)
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* +0x20 mv s0,a0 ; and a0,a0,7 ; bnez -> unimp: UBSan's check, V is 8-aligned (U_frame_hdr's closer) *)
    zstep. zstep. zstep. rewrite (land7_mod8 vA) by lia. first [brF_f K0; try clear K0| if_false].
    (* +0x2c auipc ; ld a0 (the GOT cell) ; ld s4 (the shadow base) *)
    zstep. zstep. zstep.
    (* +0x38 add s1,s0,16 ; srl s5,s1,3 ; add s5,s5,s4 ; lbu a0 shadow(V+16) ; bnez -> report *)
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV 2. zstep. zstep. if_false.
    (* +0x4c add a0,s0,24 ; srl a1,a0,3 ; add a1,a1,s4 ; lbu a1 shadow(V+24) ; bnez -> report *)
    zstep. zstep. zstep. vsh vA 24 SV ESV. shz_rd SZV 3. zstep. zstep. if_false.
    (* +0x60 ld a0,(s1) [pc] ; sd a0,24(s0) [op_off := pc] *)
    zstep. zstep.
    (* +0x68 mv a0,s0 ; jal dsl_fetch #1 (raw), on this frame's sp (sp - 64) *)
    zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V1 : VAT psegs mx vA (set_op_off v (mv_pc v))) by (vat_close; exact V) end.
    clear V.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (SZV1 : shz0 psegs mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV0| exact MU]);
      assert (SZP1 : shz psegs mx (mv_prog v) (mv_prog_len v))
        by (eapply shz_munch; [lia| lia| lia| exact BAND| apply (shz0_shz psegs); [lia| lia| exact SZP0]| exact MU]) end.
    call (dsl_fetch_specA_r2 RNG (sp + -64) vA (set_op_off v (mv_pc v)) payload lo);
      [exact V1| exact PB| exact MI| | exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| split; [exact GOT| exact SHV]
      | exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
    { destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). split; [destruct A1; split; cbn; assumption|]. cbn. unfold VSIZE. repeat split; assumption. }
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    rename MI0 into MI.
    clear V1. rewrite fetch_val_hbyte, fetch_pc_hbyte' with (payload := payload) in *. vmcbn. vmcbn_in V2. vmcbn_in PB2.
    destruct (hbyte_r2 (mv_prog_len v) payload (mv_pc v)) as [raw pc1] eqn:H1. cbn [fst snd] in V2 |- *.
    pose proof (hbyte_range (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
    (* +0x70 mv s2,a0 ; mv a0,s0 ; jal dsl_fetch #2 (lenb) *)
    zstep. zstep. zstep.
    match type of V2 with VAT psegs _ _ ?vv => set (v1 := vv) in V2 end.
    call (dsl_fetch_specA_r2 RNG (sp + -64) vA v1 payload lo);
      [exact V2| exact PB2| exact MI| | exact ST2| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact SHB2
      | exact SZV2| exact SZP2| exact RV| exact RP| exact VIM|].
    { subst v1. fpre PRE. }
    rename PC into V3. rename PC0 into PB3. rename PC1 into ST3. rename PC2 into SHB3. rename PC3 into SZV3. rename POST into SZP3.
    rename MI0 into MI.
    clear V2. subst v1. rewrite fetch_val_hbyte, fetch_pc_hbyte' with (payload := payload) in *. vmcbn. vmcbn_in V3. vmcbn_in PB3.
    destruct (hbyte_r2 (mv_prog_len v) payload pc1) as [lenb pc2] eqn:H2. cbn [fst snd] in V3 |- *.
    pose proof (hbyte_range (mv_prog_len v) payload pc1 ltac:(lia)) as [R2 P2]. rewrite H2 in R2, P2. cbn [fst snd] in R2, P2.
    (* +0x7c li a1,255 ; bne a0,a1 -> +0xa0 *)
    zstep. zstep.
    destruct (Z.eqb_spec lenb 255) as [E255|N255].
    - (* the u16 escape: lo, hi *)
      first [brF_f K; try clear K| if_false].
      (* +0x84 mv a0,s0 ; jal dsl_fetch #3 (lo) *)
      zstep. zstep.
      match type of V3 with VAT psegs _ _ ?vv => set (v2 := vv) in V3 end.
      call (dsl_fetch_specA_r2 RNG (sp + -64) vA v2 payload lo);
        [exact V3| exact PB3| exact MI| | exact ST3| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact SHB3
        | exact SZV3| exact SZP3| exact RV| exact RP| exact VIM|].
      { subst v2. fpre PRE. }
      rename PC into V4. rename PC0 into PB4. rename PC1 into ST4. rename PC2 into SHB4. rename PC3 into SZV4. rename POST into SZP4.
      rename MI0 into MI.
      clear V3. subst v2. rewrite fetch_val_hbyte, fetch_pc_hbyte' with (payload := payload) in *. vmcbn. vmcbn_in V4. vmcbn_in PB4.
      destruct (hbyte_r2 (mv_prog_len v) payload pc2) as [lo8 pc3] eqn:H3. cbn [fst snd] in V4 |- *.
      pose proof (hbyte_range (mv_prog_len v) payload pc2 ltac:(lia)) as [R3 P3]. rewrite H3 in R3, P3. cbn [fst snd] in R3, P3.
      (* +0x8c mv s3,a0 ; mv a0,s0 ; jal dsl_fetch #4 (hi) *)
      zstep. zstep. zstep.
      match type of V4 with VAT psegs _ _ ?vv => set (v3 := vv) in V4 end.
      call (dsl_fetch_specA_r2 RNG (sp + -64) vA v3 payload lo);
        [exact V4| exact PB4| exact MI| | exact ST4| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact SHB4
        | exact SZV4| exact SZP4| exact RV| exact RP| exact VIM|].
      { subst v3. fpre PRE. }
      rename PC into V5. rename PC0 into PB5. rename PC1 into ST5. rename PC2 into SHB5. rename PC3 into SZV5. rename POST into SZP5.
      rename MI0 into MI.
      clear V4. subst v3. rewrite fetch_val_hbyte, fetch_pc_hbyte' with (payload := payload) in *. vmcbn. vmcbn_in V5. vmcbn_in PB5.
      destruct (hbyte_r2 (mv_prog_len v) payload pc3) as [hi8 pc4] eqn:H4. cbn [fst snd] in V5 |- *.
      pose proof (hbyte_range (mv_prog_len v) payload pc3 ltac:(lia)) as [R4 P4]. rewrite H4 in R4, P4. cbn [fst snd] in R4, P4.
      (* +0x98 sllw a0,a0,8 ; or a0,a0,s3 *)
      zstep. zstep. rewrite (u16_of_bytes lo8 hi8) by lia. subst lenb.
      (*      ftailB inlined, one sentence per step; the earlier calls' facts cleared first *)
      try clear PB2. try clear ST2. try clear SHB2. try clear SZV2. try clear SZP2. try clear PB3. try clear ST3. try clear SHB3. try clear SZV3. try clear SZP3. try clear PB4. try clear ST4. try clear SHB4. try clear SZV4. try clear SZP4.
      pose proof SZV5 as SZVu. unfold shz0, VSIZE in SZVu. rewrite N81 in SZVu. unfold shadow_of in SZVu.
      replace (Z.shiftr vA 3 + SHB) with SV in SZVu by (unfold id in ESV; lia).
      vat_open V5.
      zstep. zstep. zstep. vsh vA 8 SV ESV. shz_rd SZVu 1. zstep. zstep. if_false.
      shz_rd SZVu 2. zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.leb_spec (lo8 + 256 * hi8) (mv_prog_len v - pc4)) as [LEf|LEf];
        [ first [brF_f Kf; try clear Kf| if_false]; zstep | first [brF_t Kf; try clear Kf| if_true] ].
      all: zstep. all: zstep. all: vsh vA 32 SV ESV. all: shz_rd SZVu 4. all: zstep. all: zstep. all: if_false.
      1: zstep. 2: zstep. all: zstep.   (* +0xe4 the frame_end store, one goal per sentence *)
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: release_frame FR ST5 sp. all: zstep. all: zstep.
      all: apply evtF_done; unfold A_frame_hdr_postA, VSIZE; do 6 eexists.
      all: (split; [unfold hdr_raw_r2, frame_hdr_fun_r2; rewrite H1, H2; replace (255 =? 255) with true by reflexivity; rewrite H3, H4; reflexivity|]).
      all: (split; [exact MU|]); (split; [exact WM|]); (split; [exact MI|]).
      all: (split; [unfold hdr_post_vmc_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2; rewrite H1, H2; replace (255 =? 255) with true by reflexivity; rewrite H3, H4; first [ replace (lo8 + 256 * hi8 <=? mv_prog_len v - pc4) with true by (symmetry; apply Z.leb_le; lia) | replace (lo8 + 256 * hi8 <=? mv_prog_len v - pc4) with false by (symmetry; apply Z.leb_gt; lia) ]; vat_close; exact V5|]).
      all: (split; [exact PB5|]); (split; [exact ST5|]).
      all: exact (SHFIN _ MU).
    - (* one length byte *)
      first [brF_t K; try clear K| if_true].
      (*      ftailB inlined, one sentence per step; the earlier calls' facts cleared first *)
      try clear PB2. try clear ST2. try clear SHB2. try clear SZV2. try clear SZP2.
      pose proof SZV3 as SZVu. unfold shz0, VSIZE in SZVu. rewrite N81 in SZVu. unfold shadow_of in SZVu.
      replace (Z.shiftr vA 3 + SHB) with SV in SZVu by (unfold id in ESV; lia).
      vat_open V3.
      zstep. zstep. zstep. vsh vA 8 SV ESV. shz_rd SZVu 1. zstep. zstep. if_false.
      shz_rd SZVu 2. zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.leb_spec lenb (mv_prog_len v - pc2)) as [LEf|LEf];
        [ first [brF_f Kf; try clear Kf| if_false]; zstep | first [brF_t Kf; try clear Kf| if_true] ].
      all: zstep. all: zstep. all: vsh vA 32 SV ESV. all: shz_rd SZVu 4. all: zstep. all: zstep. all: if_false.
      1: zstep. 2: zstep. all: zstep.   (* +0xe4 the frame_end store, one goal per sentence *)
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: release_frame FR ST3 sp. all: zstep. all: zstep.
      all: apply evtF_done; unfold A_frame_hdr_postA, VSIZE; do 6 eexists.
      all: (split; [unfold hdr_raw_r2, frame_hdr_fun_r2; rewrite H1, H2; replace (lenb =? 255) with false by (symmetry; apply Z.eqb_neq; exact N255); reflexivity|]).
      all: (split; [exact MU|]); (split; [exact WM|]); (split; [exact MI|]).
      all: (split; [unfold hdr_post_vmc_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2; rewrite H1, H2; replace (lenb =? 255) with false by (symmetry; apply Z.eqb_neq; exact N255); first [ replace (lenb <=? mv_prog_len v - pc2) with true by (symmetry; apply Z.leb_le; lia) | replace (lenb <=? mv_prog_len v - pc2) with false by (symmetry; apply Z.leb_gt; lia) ]; vat_close; exact V3|]).
      all: (split; [exact PB3|]); (split; [exact ST3|]).
      all: exact (SHFIN _ MU).
  Qed.
End FHAr2.
