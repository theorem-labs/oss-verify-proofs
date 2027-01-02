(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/omx-clap-core/fuzz_state/proofs/lib/Reusable/YP0i.v: its sym_step_sh_soundP, renamed amo_step_sound and restated for the atomic memory instructions; its amo_step_skeleton follows sym_step_skeleton of ProofKit/Reusable/YP0k.v. *)
(* A proved step rule for amoadd.w/d and amoswap.w/d on our sstate executor.

   LPS (Riscv/Sem.v, `exec`, case `Amo`) gives a single-hart AMO as: trap unless the address is naturally aligned
   (amo_aligned); load the old value (32 or 64 bits); store `amo_val op old src` (src truncated to 32 bits for .w);
   write rd := old (sign-extended for .w); and invalidate a reservation on the same address (inval_resv).  The aq/rl
   bits are ignored by LPS (a sequential single-hart model), so the rule ignores them too.

   The rule fires only when the symbolic state holds no reservation (ss_resv = None), so inval_resv is the identity,
   and then gives: rd := sload (signed, so sign-extended for .w), memory := sstore of the new value
   (s_alu2 ADD old src for amoadd, src for amoswap), reservation None.  Any other case returns None and the caller
   falls back to the old step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK0o YP0m YP0e YP09 YP02 YP0l YP00 YP0k.
Import ListNotations.
Open Scope Z_scope.

Definition amo_new (G : facts) (op : amoop) (old v : sv) : option sv :=
match op with
| AMO_SWAP => Some v
| AMO_ADD => Some (s_alu2 G ALU_ADD old v)
| _ => None
end.

Lemma signed_mod32 : forall o : bv 32, bv_signed o mod 2 ^ 32 = bv_unsigned o.
Proof.
intros o. unfold bv_signed, bv_swrap, bv_wrap. change (bv_modulus 32) with (2 ^ 32).
set (h := bv_half_modulus 32). rewrite Zminus_mod_idemp_l.
replace (bv_unsigned o + h - h) with (bv_unsigned o) by ring. apply Z.mod_small.
pose proof (bv_unsigned_in_range _ o) as Hr. change (bv_modulus 32) with (2 ^ 32) in Hr. lia.
Qed.
Lemma low32_add_sext : forall (o : bv 32) (s : word),
  low32 (alu64 ALU_ADD (sext 64 o) s) = (o + low32 s)%bv.
Proof.
intros o s. apply bv_eq. unfold low32. cbn [alu64 alu].
rewrite extract_unsigned_mod, !bv_add_unsigned, extract_unsigned_mod.
change (2 ^ Z.of_N 32) with (2 ^ 32).
assert (HA : bv_unsigned (sext 64 o) mod 2 ^ 32 = bv_unsigned o).
{ unfold sext. rewrite bv_sign_extend_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_mod_divide by (exists (2 ^ 32); reflexivity). apply signed_mod32. }
unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64). change (bv_modulus 32) with (2 ^ 32).
rewrite Z.mod_mod_divide by (exists (2 ^ 32); reflexivity).
rewrite Zplus_mod, HA. rewrite (Zplus_mod (bv_unsigned o) (bv_unsigned s mod 2 ^ 32)).
rewrite Z.mod_mod by lia. rewrite (Z.mod_small (bv_unsigned o)); [reflexivity|].
pose proof (bv_unsigned_in_range _ o) as Hr. change (bv_modulus 32) with (2 ^ 32) in Hr. lia.
Qed.

Section d. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.

Definition amo_step (ss : sstate) : option sstate :=
match clookup tbl (ss_pc ss) with
| None => None
| Some wz =>
  let w := Z_to_bv 32 wz in
  if is_ecall w then None else
  match decode_any w with
  | Some (Amo op wd _ _ rd rs1 rs2, isz) =>
    if negb (isz =? 4) then None else
    match ss_resv ss with
    | Some _ => None
    | None =>
      let G := ss_facts ss in
      let a := sr_get (ss_regs ss) rs1 in
      if negb (aligned_dec G a (amo_bytes_of wd)) then None else
      match addr_of a with
      | None => None
      | Some (b, off) =>
        match sload segs G (ss_mem ss) b off (amo_sz wd) true with
        | None => None
        | Some old =>
          match amo_new G op old (sr_get (ss_regs ss) rs2) with
          | None => None
          | Some nv =>
            match sstore (ss_mem ss) b off (amo_sz wd) nv with
            | None => None
            | Some m' => Some (mkSST (ss_pc ss + 4) (sr_set (ss_regs ss) rd old) (ss_fregs ss) m' None G)
            end
          end
        end
      end
    end
  | _ => None
  end
end.

(* the bytes LPS stores are the bytes the symbolic store records *)
Lemma amo_bytes_w : forall E G op old v nv bs,
  amo_new G op old v = Some nv -> facts_ok E G ->
  sv_denot E old = load_result SZ4 true (le_bytes_to_word bs) ->
  Z_to_le_bytes 4 (bv_unsigned (amo_val op (bv_extract 0 32 (le_bytes_to_word bs)) (low32 (sv_denot E v))))
  = st_bytes 4 (sv_denot E nv).
Proof.
intros E G op old v nv bs Hn HG Hold. rewrite <- st_bytes_32. f_equal. f_equal.
destruct op; cbn in Hn; try discriminate Hn; injection Hn as <-; cbn [amo_val].
- reflexivity.
- rewrite s_alu2_sound by exact HG. rewrite Hold. cbn [load_result nbits].
  symmetry. apply low32_add_sext.
Qed.
Lemma amo_bytes_d : forall E G op old v nv bs,
  amo_new G op old v = Some nv -> facts_ok E G ->
  sv_denot E old = load_result SZ8 true (le_bytes_to_word bs) ->
  Z_to_le_bytes 8 (bv_unsigned (amo_val op (bv_extract 0 64 (le_bytes_to_word bs)) (sv_denot E v)))
  = st_bytes 8 (sv_denot E nv).
Proof.
intros E G op old v nv bs Hn HG Hold. rewrite <- st_bytes_64. f_equal. f_equal.
rewrite bv_extract_0_64.
destruct op; cbn in Hn; try discriminate Hn; injection Hn as <-; cbn [amo_val].
- reflexivity.
- rewrite s_alu2_sound by exact HG. rewrite Hold. reflexivity.
Qed.

Section g.
Hypothesis Htbl : table_ok segs tbl.
Theorem amo_step_sound : forall E ss ss' ms,
  st_okF segs E ss ms -> amo_step ss = Some ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss ss' ms HS H.
destruct ms as [regs fregs pcv pend resv fcsr mem rom].
destruct HS as (Hfr & Hpc & Hpend & Hresv & Hfcsr & Hrom & Hregs & Hmem & HG); cbn in *.
subst pcv pend rom.
unfold amo_step in H.
destruct (clookup tbl (ss_pc ss)) as [wz|] eqn:Hlk; [|discriminate].
pose proof (Htbl (ss_pc ss) wz Hlk) as Hf. cbv zeta in H.
rewrite (step_on_fetch segs _ (Z_to_bv 32 wz)) by exact Hf.
rewrite (decode_exec_compat segs). destruct (is_ecall (Z_to_bv 32 wz)) eqn:Hec; [discriminate|].
destruct (decode_any (Z_to_bv 32 wz)) as [[i isz]|] eqn:Hd; [|discriminate].
destruct i; try discriminate.
destruct (isz =? 4) eqn:Hsz; cbn [negb] in H; [|discriminate]. apply Z.eqb_eq in Hsz. subst isz.
destruct (ss_resv ss) as [rv0|] eqn:Hrv; [discriminate|]. cbn in Hresv. subst resv.
destruct (aligned_dec (ss_facts ss) (sr_get (ss_regs ss) rs1) (amo_bytes_of w)) eqn:Hal;
  cbn [negb] in H; [|discriminate].
destruct (addr_of (sr_get (ss_regs ss) rs1)) as [[b off]|] eqn:Hao; [|discriminate].
destruct (sload segs (ss_facts ss) (ss_mem ss) b off (amo_sz w) true) as [old|] eqn:Hsl; [|discriminate].
destruct (amo_new (ss_facts ss) op old (sr_get (ss_regs ss) rs2)) as [nv|] eqn:Hnv; [|discriminate].
destruct (sstore (ss_mem ss) b off (amo_sz w) nv) as [m'|] eqn:Hst; [|discriminate].
injection H as <-.
pose proof (sload_sound segs E _ mem _ _ _ _ _ old HG Hmem Hsl) as (bs & Hrd & Hv).
pose proof (sstore_sound segs E mem _ _ _ _ _ m' Hmem Hst) as [Hok Hmem'].
pose proof (addr_of_sound E (ss_facts ss) _ b off HG Hao) as Haddr.
assert (Hamo : amo_aligned w (sv_denot E (sr_get (ss_regs ss) rs1)) = true).
{ unfold amo_aligned. apply Z.eqb_eq.
  apply (aligned_dec_sound P1_trk E (ss_facts ss)); [exact HG| destruct w; cbn; lia |].
  destruct w; exact Hal. }
assert (HR : forall r, rget (Core regs fregs (Z_to_bv 64 (ss_pc ss)) fcsr None) r
  = sv_denot E (sr_get (ss_regs ss) r)).
{ intros r. rewrite rget_regs. apply Hregs. }
cbv beta iota zeta delta
  [interp_eff0 RiscvSemantics.width_bytes Sem.exec Sem.with_regs Sem.with_pc Sem.with_resv Sem.inval_resv
   Sem.c_regs Sem.c_fregs Sem.c_pc Sem.c_fcsr Sem.c_resv
   ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom ms_fregs ms_fcsr].
rewrite !HR. rewrite Hamo. cbn [negb]. rewrite Haddr in *.
destruct w; cbn [amo_sz nbytes nbits] in Hrd, Hv, Hok, Hmem';
  cbv beta iota zeta delta [interp_eff0 RiscvSemantics.width_bytes];
  rewrite ov_rdn, Hrd, Hok; rewrite ?rset_core;
  cbv beta iota zeta delta [Sem.c_regs Sem.c_fregs Sem.c_pc Sem.c_fcsr Sem.c_resv].
- rewrite (amo_bytes_w E (ss_facts ss) op old _ nv bs Hnv HG Hv), write_to_mem_wbytes.
  eexists. split; [reflexivity|]. split.
  + unfold st_okF; cbn.
    split; [exact Hfr|]. split; [apply pc_plus4|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hfcsr|]. split; [reflexivity|]. split; [|exact (conj Hmem' HG)].
    apply regs_ok_set'; [exact Hregs|]. rewrite Hv. reflexivity.
  + cbn [ms_mem]. eapply store_region_frame; [exact Hmem| | cbn; lia].
    unfold sstore in Hst. unfold st_bytes. rewrite length_zbytes. exact Hst.
- rewrite (amo_bytes_d E (ss_facts ss) op old _ nv bs Hnv HG Hv), write_to_mem_wbytes.
  eexists. split; [reflexivity|]. split.
  + unfold st_okF; cbn.
    split; [exact Hfr|]. split; [apply pc_plus4|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hfcsr|]. split; [reflexivity|]. split; [|exact (conj Hmem' HG)].
    apply regs_ok_set'; [exact Hregs|]. rewrite Hv, bv_extract_0_64. reflexivity.
  + cbn [ms_mem]. eapply store_region_frame; [exact Hmem| | cbn; lia].
    unfold sstore in Hst. unfold st_bytes. rewrite length_zbytes. exact Hst.
Qed.
End g.
Lemma amo_step_skeleton : forall ss ss',
  amo_step ss = Some ss' -> skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros ss ss' H. unfold amo_step in H.
repeat match type of H with
| context [sstore ?rs ?b ?off ?sz ?v] =>
  destruct (sstore rs b off sz v) eqn:?Hst; [|try discriminate]
| context [match ?x with _ => _ end] => destruct x; try discriminate
end.
all: try (injection H as <-; cbn; eapply store_region_skeleton; eassumption).
Qed.
End d.
Print Assumptions amo_step_sound.
