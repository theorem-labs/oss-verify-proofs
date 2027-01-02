(*            (shared C5               , rules                ):                                 ,                 11-15 text                                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   RETARGET (             ,                     , by                 after retarget_r5): the nine 11-15 decimal at_pc code points are named as (addr! (AddrAU.f_inflateSync + off)), off = 0x220, 0x250, 0x280, 0x2b0, 0x2d8, 0x2e0, 0x2e8, 0x2ec, 0x314 (               over the Both AddrA; fz_inflateSync = 2224 on both images). Nothing else changed. *)
(*                      (                          , split off              's              ;                         ):     
   SPEED EDITION of              's text                                   ONLY CHANGE: the four byte-count cases after
   `destruct NN` are four bullets (                      ): each holds, for its one goal, the round-0 chain, `rend`, its own
   rounds (the old `1:` / `2-4:` / `2:` / `3-4:` / `3:` / `4:` sentences, each split at its top-level `;`) and the common
   tail, verbatim. Round b1 had five multi-goal sentences over 2 s (worst 4.70 s). Then the Qed split (2.80 s as one
   Qed): each bullet's body is a Section lemma drain_n1A .. drain_n4A over its case's proof state (                  from
         dumps; context pruned to the names the body uses, the arithmetic, wmono, rng and mem_inv facts), and each bullet
   is `exact (drain_nkA ..)`; the round-0 chain is two sentences. Proof only; no statement changes. *)
(*                             (      ): over                                                                    1 border Require(s) re-pointed at the twin's D17b/ texts, 11 line(s) changed; nothing else differs *)
(*              (               ),           , edition r0 of D17b/Both/DUA/Zi/A_isyncDrainA.v (row owner mmap-port; this
   edition is on team-lead's word, relaying                       ). BASE: the moved copy in trial tree tdl, md5
                                     ONLY CHANGE: the nine `at_pc` code points at l.243-257 of the base, each minus
   0xde8 (inflateSync's entry in the base's layout -> AddrAU.f_inflateSync at 17b; the function is EQUAL in prep-d17b's stretch
   summary, 2224 bytes): the points inflateSync + 0x2d8, + 0x220, + 0x2e0, + 0x250, + 0x2e8,
   + 0x280, + 0x2b0, + 0x2ec, + 0x314 (the same offsets in both layouts). Checked against the 17b listing
   (                            219d2349): inflateSync + 0x2d8 li a5,1; + 0x2e0 li a5,2; + 0x2e8 li a5,3; + 0x2b0 li a5,4; + 0x2ec add
   a2,s4,156. No statement changes. *)
(* BOTH-image text Both/DUA/Zi/A_isyncDrainA.v (mmap-port (               ),           ;             's marker
                                                  , unit-d's stop line): the both RE-WALK of DUA/Zi/A_isyncDrainA.v.
   The both inflateSync (at its f_inflateSync entry, both listing l.120795-      ) drains at + 0x164 .. + 0x368 with NO fake frame:
   the 4-byte sync buffer is four bytes of its own frame (SB + 36 .. SB + 39), the byte store loop is UNROLLED into
   up to four rounds (each: the byte, hold >>= 8, bits -= 8, out when bits < 8 with a5 = the count; after the fourth
   UBSan's bound check `bltu a5,a3` to `unimp`), have := 0 is stored before the buffer search
   (A_isyncLoopA.bsearch_loopA, no shadow check), then have := got. The head [isync_drainA] is RE-STATED (OLD / NEW
   row to             ): pc + 0x164, the buffer cells at SB + 36 in place of F + 32 and the frame's shadow, and the
   exit at + 0x368 with s3 = &mode, s7 = its shadow address; [drain_postA] is the template's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSyncLemP.   (* the image-free model lemmas, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncLoopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF.   (* shb_off *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendF.shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Lemma nshz_alI : forall P len, P mod 8 = 0 -> 0 <= P -> len mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len HP HP0 HL HL0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  f_equal. Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_litI : forall x, 0 <= x < 2^32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma land_m8I : forall b, 0 <= b < 2^64 -> Z.land b 18446744073709551608 = 8 * (b / 8).
Proof.
  intros b Hb.
  replace 18446744073709551608 with (Z.land (Z.ones 64) (Z.lnot (Z.ones 3))) by reflexivity.
  rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2^3) with 8. lia.
Qed.

(** the four struct cells the drain leaves: in SYNC as they were; else SYNC, hold >> bits, 0, and the buffer search's
    got (ZiSyncLemP.pre_sync_drain's text) *)
Definition drain_postA (mode bits hold have : Z) : Z * Z * Z * Z :=
  if mode =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.SYNC then (mode, hold, bits, have)
  else (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.SYNC, Z.shiftr hold bits, 0,
        fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateSync.syncsearch 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8)) (Z.to_nat (bits / 8))))).

Lemma bvland8I : forall x, Z_to_bv 8 (Z.land x 255) = Z_to_bv 8 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Zmod_mod.
Qed.

Lemma rw_cells_bytesI : forall segs m A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at segs m A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes cs).
Proof. intros segs m A cs [[_ H] _]. exact H. Qed.

Lemma bytes_at_prefixI : forall segs m A l1 l2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at segs m A (l1 ++ l2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at segs m A l1.
Proof. intros segs m A l1 l2 H. apply bytes_at_app in H. exact (proj1 H). Qed.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
(* the drain's arithmetic on the bits cell and its register copies: sign-extensions, wraps and unsigned reads of small
   values, as lia can bound them *)
Local Ltac bnorm :=
  repeat match goal with
  | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 ?v)] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.sx32_small v) by lia
  | |- context [bv_swrap 32 ?v] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.swrap32_small v) by lia
  | |- context [bv_unsigned (Z_to_bv 64 ?v)] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit v) by lia
  end.
Local Ltac bnormH H :=
  repeat match type of H with
  | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 ?v)] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.sx32_small v) in H by lia
  | context [bv_swrap 32 ?v] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.swrap32_small v) in H by lia
  | context [bv_unsigned (Z_to_bv 64 ?v)] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit v) in H by lia
  end.
(* the pc is the code point v (a check: fails loudly elsewhere) *)
Local Ltac at_pc v :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ ?pc _ _ _ _) =>
      let u := eval vm_compute in (bv_unsigned pc) in
      tryif constr_eq u v then idtac else fail 1 "at_pc: the pc is" u "not" v
  end.
(* a round's last branch, `bltu t1,t2` (the fourth round's `bltu a5,a3`), decided by the count bits / 8 (EN) *)
Local Ltac rend CHB EN :=
  bnorm; bnormH CHB; unfold bv_ltu; bnorm;
  let KX := fresh "KX" in
  if_cases KX; zify_cond KX; try (exfalso; clear - KX EN; lia).
(* rounds 1 .. 3 (+ 0x220 / + 0x250 / + 0x280): lbu t1,0(a6) (hold's shadow) ; sb t0,k(sp) ; bnez t1 ;
   srl t0,a7,8 (k - 35) ; sd t0,0(a3) ; lb t1,0(a5) (bits' shadow) ; bnez t1 ; lw t1,0(a2) ; addw t1,t1,-8 ;
   li t2,8 ; sw t1,0(a2) ; bltu t1,t2 (the fourth: a6 / a3 / a5 for t1 / t0 / t2, and bltu a5,a3) *)
Local Ltac rmid SZS :=
  sh_rd SZS 12; zstep; zstep; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.le1_Z; mem_after_store; zstep; if_false; zstep; zstep;
  sh_rd SZS 13; zstep; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_flag.sxb_small 0) by lia; zstep; if_false; zstep; zstep; zstep; zstep; zstep.
(* the buffer search's side goals (the KONT goal falls through every arm) *)
Local Ltac bs_side BB BLN RSB :=
  first [ exact BB
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes_range
        | reflexivity
        | (intros _; rewrite BLN; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB| lia| lia])
        | (rewrite ?BLN; lia) ].
Section DrainA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the both drain (both listing l.120885 .., inflateSync + 0x164 .. + 0x368): s4 = S, s5 = the shadow base, sp = SB.
      s3 := &mode, s7 := its shadow address; in SYNC straight to + 0x368. Else mode := SYNC, hold >>= bits & 7,
      bits &= ~7, then up to four UNROLLED byte rounds (the byte to SB + 36 + k, hold >>= 8, bits -= 8; out when
      bits < 8, a5 = the count), have := 0, and the buffer search (A_isyncLoopA.bsearch_loopA) over the four bytes of
      the both frame at SB + 36; have := got. a0 / a1 / a4 (strm, &avail_in, its shadow address) are not touched *)
  Definition isync_drainA : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (S SB mode bits hold have : Z) (c0 c1 c2 c3 : byte)
           (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
            : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
      (* placement: the state, the frame *)
      S mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> 0 < S ->
      SB mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng SB 40 -> 0 < SB -> (S + 7176 <= SB \/ SB + 40 <= S) ->
      (* the cells *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz mode)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz hold); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz bits)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 156) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz have)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SB + 36) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 c0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 c1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 c2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 c3] ->
      (* the shadow *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 7176 ->
      (* the ranges *)
      16180 <= mode <= 16211 -> 0 <= bits < 40 -> 0 <= hold < 2 ^ bits -> 0 <= have < 2 ^ 32 ->
      (* the footprint *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 897 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SB + 36) 4 ->
      (* the continuation, at + 0x368 *)
      (forall (mX : mem) (y5 y6 y7 y12 y13 y15 y16 y17 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m mX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX ->
         (let '(md, hd, bt, hv) := drain_postA mode bits hold have in
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (S + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz md)] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (S + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz hd); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz bt)]
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (S + 156) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) ->
         Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17 x18 (wz (S + 8)) (wz S)
                    (wz 2147450880) x22 (wz (Z.shiftr (S + 8) 3 + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31)
               FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x368))) fc None mX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz S) (wz 2147450880) x22 x23
                 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x164))) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma drain_n4A :
    forall (RNG : footprint),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (Q : machine_state -> Prop),
    forall (m : mem),
    forall (S SB mode bits hold have : Z),
    forall (c0 c1 c2 c3 : byte),
    forall (x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (m0 m2 : mem),
    forall (MI : mem_inv psegs m2),
    forall (S16 : S mod 16 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (S0 : 0 < S),
    forall (SB16 : SB mod 16 = 0),
    forall (SBM : 0 <= SB /\ SB + 40 <= 2147450880 \/ 17594333495296 <= SB /\ SB + 40 <= 2 ^ 47),
    forall (SB0 : 0 < SB),
    forall (APSB : S + 7176 <= SB \/ SB + 40 <= S),
    forall (CHV : rw_cells psegs m2 (S + 156) [C4 (wz have)]),
    forall (CBUF : rw_cells psegs m2 (SB + 36) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (SVS : Z),
    forall (SZS : u8ro psegs m2 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (RMD : 16180 <= mode <= 16211),
    forall (RBT : 0 <= bits < 40),
    forall (RHD : 0 <= hold < 2 ^ bits),
    forall (RHV : 0 <= have < 2 ^ 32),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG SVS 897),
    forall (RSB : rng RNG (SB + 36) 4),
    forall (K : forall (mX : mem) (y5 y6 y7 y12 y13 y15 y16 y17 : word), munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegs m mX -> mem_inv psegs mX -> (let '(md, hd, bt, hv) := drain_postA mode bits hold have in rw_cells psegs mX (S + 8) [C4 (wz md)] /\ rw_cells psegs mX (S + 96) [C8 (wz hd); C4 (wz bt)] /\ rw_cells psegs mX (S + 156) [C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) -> Q (MS (mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17 x18 (wz (S + 8)) (wz S) (wz 2147450880) x22 (wz ((Z.shiftr (S + 8) 3) + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAU.f_inflateSync + 0x368))) fc None mX (seg_rom psegs))),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (MU : munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
    forall (WM : wmono psegs m m2),
    forall (ESP1 : SVS + 1 = (Z.shiftr (S + 8) 3) + 2147450880),
    forall (RD : ov_read_bytes psegs m (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (KS : mode <> 16211),
    forall (CMD : rw_cells psegs m2 (S + 8) [C4 (wz 16211)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 13)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVS + 12)) 1 = Some [Z_to_bv 8 0]),
    forall (h : Z),
    forall (Eh : h = (Z.shiftr hold (bits mod 8))),
    forall (CHB : rw_cells psegs m2 (S + 96) [C8 (wz h); C4 (wz (8 * 4))]),
    forall (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land bits 7) 63) = h),
    forall (HH : 0 <= h < 2 ^ 40),
    forall (KB0 : 7 < bits),
    forall (EN : bits / 8 = 4),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (wz (SVS + 13))) TEmpty) (Some (wz (8 * 4))) (TNode TEmpty (Some (wz (SVS + 1))) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (wz (S + 8))) TEmpty) (Some x11) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (wz bits)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some (wz h)) (TNode (TNode TEmpty (Some (wz 2147450880)) TEmpty) (Some (wz (S + 96))) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (wz (SVS + 12))) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (wz S)) TEmpty) (Some (wz (S + 104))) (TNode TEmpty (Some x28) TEmpty))) (Some (wz SB)) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some (wz 7)) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) FR (wz (addr! (AddrAU.f_inflateSync + 0x1ec))) fc None m2 (seg_rom psegs)).
  Proof.
    intros RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN.
      (* round 0 (+ 0x1ec): lbu a7,0(a6) (hold's shadow) ; bnez ; ld a7,0(a3) (h) ; srl t0,a7,8 ; sd t0,0(a3) ;
         lb t1,0(a5) (bits' shadow) ; sb a7,36(sp) ; bnez t1 ; lw t1,0(a2) ; addw t1,t1,-8 ; li t2,8 ; sw t1,0(a2) ;
         bltu t1,t2 *)
      (sh_rd SZS 12; zstep; zstep; if_false; zstep; zstep; zstep).
      (sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; rewrite ShadowKitA.le1_Z; mem_after_store; zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      rend CHB EN.
      at_pc (addr! (AddrAU.f_inflateSync + 0x220)). rmid SZS. rend CHB EN.
      at_pc (addr! (AddrAU.f_inflateSync + 0x250)). rmid SZS. rend CHB EN.
      (* n = 4: the fourth round (+ 0x280), its bltu a5,a3 never taken (the trap); + 0x2b0: li a5,4 ; j + 0x2ec *)
      at_pc (addr! (AddrAU.f_inflateSync + 0x280)). rmid SZS. rend CHB EN. at_pc (addr! (AddrAU.f_inflateSync + 0x2b0)). zstep. zstep.
      all: at_pc (addr! (AddrAU.f_inflateSync + 0x2ec)).
      (* + 0x2ec: add a2,s4,156 ; srl a3,a2,3 ; add a3,a3,s5 ; lb a3,0(a3) (have's shadow) ; bnez ; li a6,0 ; li a3,0 ;
         sw zero,0(a2) (have := 0) ; add a7,sp,36 ; li t0,4 *)
      all: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      all: at_pc (addr! (AddrAU.f_inflateSync + 0x314)).
      all: bnormH CHB.
      (* + 0x314: the buffer search over the n stored bytes, bl = drain_bytes h n *)
      all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
             assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
      all: lazymatch type of ENN with _ = ?n => set (bl := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes h n) end.
      all: lazymatch type of EN with _ = ?k => assert (BLN : ZIface.zlength bl = k)
             by (unfold bl; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes_len; reflexivity) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (BB : bytes_at psegs mm (SB + 36) (to_bytes bl))
               by (unfold bl, to_bytes; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                   rewrite ?Z.shiftr_shiftr by lia;
                   apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                   eapply bytes_at_prefixI; exact CBUF) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := SB + 36) (bl := bl) (j := 0) (g := 0) end.
      all: try bs_side BB BLN RSB.
      (* + 0x354: srl a5,a2,3 ; add a5,a5,s5 ; lb a5,0(a5) (have's shadow) ; bnez ; sw a3,0(a2) (have := got) *)
      all: intros G N y6 y7 KG.
      all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
            if_false; zstep; apply evtF_done).
      all: rewrite ESP1.
      all: eapply K; [exact MU| exact WM| exact MI| ].
      all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      all: assert (EG : fst (InflateSync.syncsearch 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                         (Z.to_nat (bits / 8)))) = G)
             by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
                 rewrite KG; reflexivity).
      all: rewrite EG.
      all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
             replace (Z.shiftr hold bits) with v
               by (rewrite Eh, ?Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
      all: pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
      all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma drain_n3A :
    forall (RNG : footprint),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (Q : machine_state -> Prop),
    forall (m : mem),
    forall (S SB mode bits hold have : Z),
    forall (c0 c1 c2 c3 : byte),
    forall (x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (m0 m2 : mem),
    forall (MI : mem_inv psegs m2),
    forall (S16 : S mod 16 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (S0 : 0 < S),
    forall (SB16 : SB mod 16 = 0),
    forall (SBM : 0 <= SB /\ SB + 40 <= 2147450880 \/ 17594333495296 <= SB /\ SB + 40 <= 2 ^ 47),
    forall (SB0 : 0 < SB),
    forall (APSB : S + 7176 <= SB \/ SB + 40 <= S),
    forall (CHV : rw_cells psegs m2 (S + 156) [C4 (wz have)]),
    forall (CBUF : rw_cells psegs m2 (SB + 36) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (SVS : Z),
    forall (SZS : u8ro psegs m2 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (RMD : 16180 <= mode <= 16211),
    forall (RBT : 0 <= bits < 40),
    forall (RHD : 0 <= hold < 2 ^ bits),
    forall (RHV : 0 <= have < 2 ^ 32),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG SVS 897),
    forall (RSB : rng RNG (SB + 36) 4),
    forall (K : forall (mX : mem) (y5 y6 y7 y12 y13 y15 y16 y17 : word), munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegs m mX -> mem_inv psegs mX -> (let '(md, hd, bt, hv) := drain_postA mode bits hold have in rw_cells psegs mX (S + 8) [C4 (wz md)] /\ rw_cells psegs mX (S + 96) [C8 (wz hd); C4 (wz bt)] /\ rw_cells psegs mX (S + 156) [C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) -> Q (MS (mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17 x18 (wz (S + 8)) (wz S) (wz 2147450880) x22 (wz ((Z.shiftr (S + 8) 3) + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAU.f_inflateSync + 0x368))) fc None mX (seg_rom psegs))),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (MU : munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
    forall (WM : wmono psegs m m2),
    forall (ESP1 : SVS + 1 = (Z.shiftr (S + 8) 3) + 2147450880),
    forall (RD : ov_read_bytes psegs m (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (KS : mode <> 16211),
    forall (CMD : rw_cells psegs m2 (S + 8) [C4 (wz 16211)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 13)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVS + 12)) 1 = Some [Z_to_bv 8 0]),
    forall (h : Z),
    forall (Eh : h = (Z.shiftr hold (bits mod 8))),
    forall (CHB : rw_cells psegs m2 (S + 96) [C8 (wz h); C4 (wz (8 * 3))]),
    forall (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land bits 7) 63) = h),
    forall (HH : 0 <= h < 2 ^ 40),
    forall (KB0 : 7 < bits),
    forall (EN : bits / 8 = 3),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (wz (SVS + 13))) TEmpty) (Some (wz (8 * 3))) (TNode TEmpty (Some (wz (SVS + 1))) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (wz (S + 8))) TEmpty) (Some x11) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (wz bits)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some (wz h)) (TNode (TNode TEmpty (Some (wz 2147450880)) TEmpty) (Some (wz (S + 96))) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (wz (SVS + 12))) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (wz S)) TEmpty) (Some (wz (S + 104))) (TNode TEmpty (Some x28) TEmpty))) (Some (wz SB)) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some (wz 7)) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) FR (wz (addr! (AddrAU.f_inflateSync + 0x1ec))) fc None m2 (seg_rom psegs)).
  Proof.
    intros RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN.
      (* round 0 (+ 0x1ec): lbu a7,0(a6) (hold's shadow) ; bnez ; ld a7,0(a3) (h) ; srl t0,a7,8 ; sd t0,0(a3) ;
         lb t1,0(a5) (bits' shadow) ; sb a7,36(sp) ; bnez t1 ; lw t1,0(a2) ; addw t1,t1,-8 ; li t2,8 ; sw t1,0(a2) ;
         bltu t1,t2 *)
      (sh_rd SZS 12; zstep; zstep; if_false; zstep; zstep; zstep).
      (sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; rewrite ShadowKitA.le1_Z; mem_after_store; zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      rend CHB EN.
      at_pc (addr! (AddrAU.f_inflateSync + 0x220)). rmid SZS. rend CHB EN.
      at_pc (addr! (AddrAU.f_inflateSync + 0x250)). rmid SZS. rend CHB EN.
      (* n = 3, + 0x2e8: li a5,3 (falls into + 0x2ec) *)
      at_pc (addr! (AddrAU.f_inflateSync + 0x2e8)). zstep.
      all: at_pc (addr! (AddrAU.f_inflateSync + 0x2ec)).
      (* + 0x2ec: add a2,s4,156 ; srl a3,a2,3 ; add a3,a3,s5 ; lb a3,0(a3) (have's shadow) ; bnez ; li a6,0 ; li a3,0 ;
         sw zero,0(a2) (have := 0) ; add a7,sp,36 ; li t0,4 *)
      all: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      all: at_pc (addr! (AddrAU.f_inflateSync + 0x314)).
      all: bnormH CHB.
      (* + 0x314: the buffer search over the n stored bytes, bl = drain_bytes h n *)
      all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
             assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
      all: lazymatch type of ENN with _ = ?n => set (bl := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes h n) end.
      all: lazymatch type of EN with _ = ?k => assert (BLN : ZIface.zlength bl = k)
             by (unfold bl; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes_len; reflexivity) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (BB : bytes_at psegs mm (SB + 36) (to_bytes bl))
               by (unfold bl, to_bytes; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                   rewrite ?Z.shiftr_shiftr by lia;
                   apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                   eapply bytes_at_prefixI; exact CBUF) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := SB + 36) (bl := bl) (j := 0) (g := 0) end.
      all: try bs_side BB BLN RSB.
      (* + 0x354: srl a5,a2,3 ; add a5,a5,s5 ; lb a5,0(a5) (have's shadow) ; bnez ; sw a3,0(a2) (have := got) *)
      all: intros G N y6 y7 KG.
      all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
            if_false; zstep; apply evtF_done).
      all: rewrite ESP1.
      all: eapply K; [exact MU| exact WM| exact MI| ].
      all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      all: assert (EG : fst (InflateSync.syncsearch 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                         (Z.to_nat (bits / 8)))) = G)
             by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
                 rewrite KG; reflexivity).
      all: rewrite EG.
      all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
             replace (Z.shiftr hold bits) with v
               by (rewrite Eh, ?Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
      all: pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
      all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma drain_n2A :
    forall (RNG : footprint),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (Q : machine_state -> Prop),
    forall (m : mem),
    forall (S SB mode bits hold have : Z),
    forall (c0 c1 c2 c3 : byte),
    forall (x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (m0 m2 : mem),
    forall (MI : mem_inv psegs m2),
    forall (S16 : S mod 16 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (S0 : 0 < S),
    forall (SB16 : SB mod 16 = 0),
    forall (SBM : 0 <= SB /\ SB + 40 <= 2147450880 \/ 17594333495296 <= SB /\ SB + 40 <= 2 ^ 47),
    forall (SB0 : 0 < SB),
    forall (APSB : S + 7176 <= SB \/ SB + 40 <= S),
    forall (CHV : rw_cells psegs m2 (S + 156) [C4 (wz have)]),
    forall (CBUF : rw_cells psegs m2 (SB + 36) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (SVS : Z),
    forall (SZS : u8ro psegs m2 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (RMD : 16180 <= mode <= 16211),
    forall (RBT : 0 <= bits < 40),
    forall (RHD : 0 <= hold < 2 ^ bits),
    forall (RHV : 0 <= have < 2 ^ 32),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG SVS 897),
    forall (RSB : rng RNG (SB + 36) 4),
    forall (K : forall (mX : mem) (y5 y6 y7 y12 y13 y15 y16 y17 : word), munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegs m mX -> mem_inv psegs mX -> (let '(md, hd, bt, hv) := drain_postA mode bits hold have in rw_cells psegs mX (S + 8) [C4 (wz md)] /\ rw_cells psegs mX (S + 96) [C8 (wz hd); C4 (wz bt)] /\ rw_cells psegs mX (S + 156) [C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) -> Q (MS (mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17 x18 (wz (S + 8)) (wz S) (wz 2147450880) x22 (wz ((Z.shiftr (S + 8) 3) + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAU.f_inflateSync + 0x368))) fc None mX (seg_rom psegs))),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (MU : munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
    forall (WM : wmono psegs m m2),
    forall (ESP1 : SVS + 1 = (Z.shiftr (S + 8) 3) + 2147450880),
    forall (RD : ov_read_bytes psegs m (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (KS : mode <> 16211),
    forall (CMD : rw_cells psegs m2 (S + 8) [C4 (wz 16211)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 13)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVS + 12)) 1 = Some [Z_to_bv 8 0]),
    forall (h : Z),
    forall (Eh : h = (Z.shiftr hold (bits mod 8))),
    forall (CHB : rw_cells psegs m2 (S + 96) [C8 (wz h); C4 (wz (8 * 2))]),
    forall (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land bits 7) 63) = h),
    forall (HH : 0 <= h < 2 ^ 40),
    forall (KB0 : 7 < bits),
    forall (EN : bits / 8 = 2),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (wz (SVS + 13))) TEmpty) (Some (wz (8 * 2))) (TNode TEmpty (Some (wz (SVS + 1))) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (wz (S + 8))) TEmpty) (Some x11) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (wz bits)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some (wz h)) (TNode (TNode TEmpty (Some (wz 2147450880)) TEmpty) (Some (wz (S + 96))) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (wz (SVS + 12))) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (wz S)) TEmpty) (Some (wz (S + 104))) (TNode TEmpty (Some x28) TEmpty))) (Some (wz SB)) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some (wz 7)) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) FR (wz (addr! (AddrAU.f_inflateSync + 0x1ec))) fc None m2 (seg_rom psegs)).
  Proof.
    intros RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN.
      (* round 0 (+ 0x1ec): lbu a7,0(a6) (hold's shadow) ; bnez ; ld a7,0(a3) (h) ; srl t0,a7,8 ; sd t0,0(a3) ;
         lb t1,0(a5) (bits' shadow) ; sb a7,36(sp) ; bnez t1 ; lw t1,0(a2) ; addw t1,t1,-8 ; li t2,8 ; sw t1,0(a2) ;
         bltu t1,t2 *)
      (sh_rd SZS 12; zstep; zstep; if_false; zstep; zstep; zstep).
      (sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; rewrite ShadowKitA.le1_Z; mem_after_store; zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      rend CHB EN.
      at_pc (addr! (AddrAU.f_inflateSync + 0x220)). rmid SZS. rend CHB EN.
      (* n = 2, + 0x2e0: li a5,2 ; j + 0x2ec *)
      at_pc (addr! (AddrAU.f_inflateSync + 0x2e0)). zstep. zstep.
      all: at_pc (addr! (AddrAU.f_inflateSync + 0x2ec)).
      (* + 0x2ec: add a2,s4,156 ; srl a3,a2,3 ; add a3,a3,s5 ; lb a3,0(a3) (have's shadow) ; bnez ; li a6,0 ; li a3,0 ;
         sw zero,0(a2) (have := 0) ; add a7,sp,36 ; li t0,4 *)
      all: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      all: at_pc (addr! (AddrAU.f_inflateSync + 0x314)).
      all: bnormH CHB.
      (* + 0x314: the buffer search over the n stored bytes, bl = drain_bytes h n *)
      all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
             assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
      all: lazymatch type of ENN with _ = ?n => set (bl := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes h n) end.
      all: lazymatch type of EN with _ = ?k => assert (BLN : ZIface.zlength bl = k)
             by (unfold bl; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes_len; reflexivity) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (BB : bytes_at psegs mm (SB + 36) (to_bytes bl))
               by (unfold bl, to_bytes; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                   rewrite ?Z.shiftr_shiftr by lia;
                   apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                   eapply bytes_at_prefixI; exact CBUF) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := SB + 36) (bl := bl) (j := 0) (g := 0) end.
      all: try bs_side BB BLN RSB.
      (* + 0x354: srl a5,a2,3 ; add a5,a5,s5 ; lb a5,0(a5) (have's shadow) ; bnez ; sw a3,0(a2) (have := got) *)
      all: intros G N y6 y7 KG.
      all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
            if_false; zstep; apply evtF_done).
      all: rewrite ESP1.
      all: eapply K; [exact MU| exact WM| exact MI| ].
      all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      all: assert (EG : fst (InflateSync.syncsearch 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                         (Z.to_nat (bits / 8)))) = G)
             by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
                 rewrite KG; reflexivity).
      all: rewrite EG.
      all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
             replace (Z.shiftr hold bits) with v
               by (rewrite Eh, ?Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
      all: pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
      all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma drain_n1A :
    forall (RNG : footprint),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (Q : machine_state -> Prop),
    forall (m : mem),
    forall (S SB mode bits hold have : Z),
    forall (c0 c1 c2 c3 : byte),
    forall (x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (m0 m2 : mem),
    forall (MI : mem_inv psegs m2),
    forall (S16 : S mod 16 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (S0 : 0 < S),
    forall (SB16 : SB mod 16 = 0),
    forall (SBM : 0 <= SB /\ SB + 40 <= 2147450880 \/ 17594333495296 <= SB /\ SB + 40 <= 2 ^ 47),
    forall (SB0 : 0 < SB),
    forall (APSB : S + 7176 <= SB \/ SB + 40 <= S),
    forall (CHV : rw_cells psegs m2 (S + 156) [C4 (wz have)]),
    forall (CBUF : rw_cells psegs m2 (SB + 36) [C1 c0; C1 c1; C1 c2; C1 c3]),
    forall (SVS : Z),
    forall (SZS : u8ro psegs m2 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (RMD : 16180 <= mode <= 16211),
    forall (RBT : 0 <= bits < 40),
    forall (RHD : 0 <= hold < 2 ^ bits),
    forall (RHV : 0 <= have < 2 ^ 32),
    forall (RS : rng RNG S 7176),
    forall (RSS : rng RNG SVS 897),
    forall (RSB : rng RNG (SB + 36) 4),
    forall (K : forall (mX : mem) (y5 y6 y7 y12 y13 y15 y16 y17 : word), munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mX -> wmono psegs m mX -> mem_inv psegs mX -> (let '(md, hd, bt, hv) := drain_postA mode bits hold have in rw_cells psegs mX (S + 8) [C4 (wz md)] /\ rw_cells psegs mX (S + 96) [C8 (wz hd); C4 (wz bt)] /\ rw_cells psegs mX (S + 156) [C4 (wz hv)] /\ 0 <= hv < 2 ^ 32) -> Q (MS (mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 x9 x10 x11 y12 y13 x14 y15 y16 y17 x18 (wz (S + 8)) (wz S) (wz 2147450880) x22 (wz ((Z.shiftr (S + 8) 3) + 2147450880)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAU.f_inflateSync + 0x368))) fc None mX (seg_rom psegs))),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (MU : munch [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m m2),
    forall (WM : wmono psegs m m2),
    forall (ESP1 : SVS + 1 = (Z.shiftr (S + 8) 3) + 2147450880),
    forall (RD : ov_read_bytes psegs m (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (KS : mode <> 16211),
    forall (CMD : rw_cells psegs m2 (S + 8) [C4 (wz 16211)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 13)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVS + 12)) 1 = Some [Z_to_bv 8 0]),
    forall (h : Z),
    forall (Eh : h = (Z.shiftr hold (bits mod 8))),
    forall (CHB : rw_cells psegs m2 (S + 96) [C8 (wz h); C4 (wz (8 * 1))]),
    forall (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land bits 7) 63) = h),
    forall (HH : 0 <= h < 2 ^ 40),
    forall (KB0 : 7 < bits),
    forall (EN : bits / 8 = 1),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (wz (SVS + 13))) TEmpty) (Some (wz (8 * 1))) (TNode TEmpty (Some (wz (SVS + 1))) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (wz (S + 8))) TEmpty) (Some x11) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (wz bits)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some (wz h)) (TNode (TNode TEmpty (Some (wz 2147450880)) TEmpty) (Some (wz (S + 96))) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (wz (SVS + 12))) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (wz S)) TEmpty) (Some (wz (S + 104))) (TNode TEmpty (Some x28) TEmpty))) (Some (wz SB)) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some (wz 7)) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) FR (wz (addr! (AddrAU.f_inflateSync + 0x1ec))) fc None m2 (seg_rom psegs)).
  Proof.
    intros RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN.
      (* round 0 (+ 0x1ec): lbu a7,0(a6) (hold's shadow) ; bnez ; ld a7,0(a3) (h) ; srl t0,a7,8 ; sd t0,0(a3) ;
         lb t1,0(a5) (bits' shadow) ; sb a7,36(sp) ; bnez t1 ; lw t1,0(a2) ; addw t1,t1,-8 ; li t2,8 ; sw t1,0(a2) ;
         bltu t1,t2 *)
      (sh_rd SZS 12; zstep; zstep; if_false; zstep; zstep; zstep).
      (sh_rd SZS 13; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; rewrite ShadowKitA.le1_Z; mem_after_store; zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      rend CHB EN.
      (* n = 1, + 0x2d8: li a5,1 ; j + 0x2ec *)
      at_pc (addr! (AddrAU.f_inflateSync + 0x2d8)). zstep. zstep.
      all: at_pc (addr! (AddrAU.f_inflateSync + 0x2ec)).
      (* + 0x2ec: add a2,s4,156 ; srl a3,a2,3 ; add a3,a3,s5 ; lb a3,0(a3) (have's shadow) ; bnez ; li a6,0 ; li a3,0 ;
         sw zero,0(a2) (have := 0) ; add a7,sp,36 ; li t0,4 *)
      all: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia;
            zstep; if_false; zstep; zstep; zstep; zstep; zstep).
      all: at_pc (addr! (AddrAU.f_inflateSync + 0x314)).
      all: bnormH CHB.
      (* + 0x314: the buffer search over the n stored bytes, bl = drain_bytes h n *)
      all: lazymatch type of EN with _ = ?k => let n := eval vm_compute in (Z.to_nat k) in
             assert (ENN : Z.to_nat (bits / 8) = n) by (rewrite EN; reflexivity) end.
      all: lazymatch type of ENN with _ = ?n => set (bl := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes h n) end.
      all: lazymatch type of EN with _ = ?k => assert (BLN : ZIface.zlength bl = k)
             by (unfold bl; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes_len; reflexivity) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             assert (BB : bytes_at psegs mm (SB + 36) (to_bytes bl))
               by (unfold bl, to_bytes; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes map]; rewrite ?bvland8I;
                   rewrite ?Z.shiftr_shiftr by lia;
                   apply rw_cells_bytesI in CBUF; cbn [cells_bytes cbytes app] in CBUF;
                   eapply bytes_at_prefixI; exact CBUF) end.
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
             eapply (A_isyncLoopA.bsearch_loopA) with (m := mm) (B := SB + 36) (bl := bl) (j := 0) (g := 0) end.
      all: try bs_side BB BLN RSB.
      (* + 0x354: srl a5,a2,3 ; add a5,a5,s5 ; lb a5,0(a5) (have's shadow) ; bnez ; sw a3,0(a2) (have := got) *)
      all: intros G N y6 y7 KG.
      all: (zstep; zstep; sh_atx ESVS SVS S (S + 156) 19; sh_rd SZS 19; zstep; rewrite ?(sxb_small 0) by lia; zstep;
            if_false; zstep; apply evtF_done).
      all: rewrite ESP1.
      all: eapply K; [exact MU| exact WM| exact MI| ].
      all: unfold drain_postA; rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      all: assert (EG : fst (InflateSync.syncsearch 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes (Z.shiftr hold (bits mod 8))
                                                         (Z.to_nat (bits / 8)))) = G)
             by (rewrite ENN, <- Eh; unfold InflateSync.syncsearch; unfold bl in KG; cbn [skipn Z.to_nat] in KG;
                 rewrite KG; reflexivity).
      all: rewrite EG.
      all: lazymatch type of CHB with rw_cells _ _ _ [C8 (Z_to_bv 64 ?v); _] =>
             replace (Z.shiftr hold bits) with v
               by (rewrite Eh, ?Z.shiftr_shiftr by lia; f_equal; pose proof (Z.div_mod bits 8 ltac:(lia)); lia) end.
      all: pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ KG ltac:(lia)) as GR.
      all: (refine (conj CMD (conj CHB (conj CHV _))); lia).
  Qed.

  Lemma isync_drainA_ok : isync_drainA.
  Proof.
    unfold isync_drainA.
    intros RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3
      x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      MI S16 SM S0 SB16 SBM SB0 APSB CMD CHB CHV CBUF SZS RMD RBT RHD RHV RS RSS RSB K.
    cbv beta.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, SBM.
    unfold shz0 in SZS. rewrite (nshz_alI S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    unfold shadow_of, SHB in SZS, RSS.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    pose proof (munch_refl [(SB + 36, SB + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* the mode's shadow address, as the post states it *)
    assert (ESP1 : SVS + 1 = Z.shiftr (S + 8) 3 + 2147450880)
      by (symmetry; apply (shb_off S); [lia| lia| unfold id in ESVS; exact ESVS| lia| lia]).
    (* add s3,s4,8 ; srl a2,s3,3 ; add s7,a2,s5 ; lb a2,0(s7) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1.
    sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lw a2,0(s3) mode ; lui a3,4 ; addw a3,a3,-173 (SYNC) ; beq a2,a3 *)
    zstep. rewrite (Stdio_pure.sx32_small mode) by lia. zstep. zstep. zstep.
    if_cases KS; zify_cond KS.
    { (* in SYNC: straight to + 0x368 *)
      apply evtF_done. rewrite ESP1. eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_eq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      exact (conj CMD (conj CHB (conj CHV RHV))). }
    (* outside SYNC: lb a2,0(s7) ; bnez *)
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* lui a3,4 ; add a2,s4,104 ; add a3,a3,-193 ; srl a5,a2,3 ; add a3,a3,20 ; sw a3,8(s4) (mode := SYNC) ;
       add a5,a5,s5 ; lb a3,0(a5) (bits' shadow) ; bnez *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13.
    sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    (* add a3,s4,96 ; srl a6,a3,3 ; add a6,a6,s5 ; lbu a7,0(a6) (hold's shadow) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false.
    (* lwu a7,0(a2) bits ; ld t0,0(a3) hold ; li t1,7 ; and t2,a7,7 ; srl t0,t0,t2 ; and t2,a7,-8 ; sw t2,0(a2) ;
       sd t0,0(a3) ; bgeu t1,a7 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(zx32_litI bits) by lia. rewrite ?(unsigned_lit bits) by lia. rewrite ?(land_m8I bits) by lia.
    rewrite ?(zx32_litI bits) in CHB by lia. rewrite ?(unsigned_lit bits) in CHB by lia.
    rewrite ?(land_m8I bits) in CHB by lia.
    unfold bv_ltu. rewrite ?unsigned_lit by lia.
    (* the bit buffer's whole bytes: hold >> (bits & 7) *)
    assert (EH8 : Z.shiftr (Z.land hold 18446744073709551615) (Z.land (Z.land bits 7) 63) = Z.shiftr hold (bits mod 8)).
    { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
      assert (HB : hold < 2 ^ 64) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite (Z.mod_small hold) by lia.
      change 7 with (Z.ones 3). change 63 with (Z.ones 6). rewrite !Z.land_ones by lia.
      rewrite (Z.mod_small (bits mod 2 ^ 3)) by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia). reflexivity. }
    rewrite EH8 in CHB. rewrite EH8.
    remember (Z.shiftr hold (bits mod 8)) as h eqn:Eh.
    assert (HH : 0 <= h < 2 ^ 40).
    { rewrite Eh. pose proof (Z.mod_pos_bound bits 8 ltac:(lia)) as BM.
      assert (HB40 : hold < 2 ^ 40) by (apply (Z.lt_le_trans _ (2 ^ bits)); [lia| apply Z.pow_le_mono_r; lia]).
      rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (bits mod 8) ltac:(lia) ltac:(lia)) as PP.
      split; [apply Z.div_pos; lia|].
      apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; nia| lia]. }
    if_cases KB0; zify_cond KB0.
    { (* bits < 8 (+ 0x2b8): add a2,s4,156 ; srl a3,a2,3 ; add a3,a3,s5 ; lb a3,0(a3) ; bnez ; li a3,0 ;
         sw zero,0(a2) (have := 0) ; j + 0x354 *)
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia.
      zstep. if_false. zstep. zstep. zstep.
      (* + 0x354: srl a5,a2,3 ; add a5,a5,s5 ; lb a5,0(a5) ; bnez ; sw a3,0(a2) (have := got = 0) *)
      zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep.
      if_false. zstep.
      apply evtF_done. rewrite ESP1. eapply K; [exact MU| exact WM| exact MI| ].
      unfold drain_postA. rewrite (proj2 (Z.eqb_neq mode InflateState.SYNC)) by (unfold InflateState.SYNC; lia).
      replace (Z.to_nat (bits / 8)) with 0%nat by (rewrite Z.div_small by lia; reflexivity).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.drain_bytes InflateSync.syncsearch InflateSync.syncsearch_loop fst].
      replace (Z.shiftr hold bits) with h by (rewrite Eh, (Z.mod_small bits 8) by lia; reflexivity).
      replace (8 * (bits / 8)) with 0 in CHB by (rewrite Z.div_small by lia; lia).
      refine (conj CMD (conj CHB (conj CHV _))). lia. }
    assert (NN : bits / 8 = 1 \/ bits / 8 = 2 \/ bits / 8 = 3 \/ bits / 8 = 4)
      by (clear - KB0 RBT; Z.div_mod_to_equations; lia).
    destruct NN as [EN|[EN|[EN|EN]]]; rewrite EN in CHB; rewrite ?EN.
    - (* n = 1 *)
      exact (drain_n1A RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN).
    - (* n = 2 *)
      exact (drain_n2A RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN).
    - (* n = 3 *)
      exact (drain_n3A RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN).
    - (* n = 4 *)
      exact (drain_n4A RNG FR fc Q m S SB mode bits hold have c0 c1 c2 c3 x1 x3 x4 x8 x9 x10 x11 x14 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 m0 m2 MI S16 SM S0 SB16 SBM SB0 APSB CHV CBUF SVS SZS RMD RBT RHD RHV RS RSS RSB K SVSB HN897 ESVS MU WM ESP1 RD KS CMD RD0 RD1 h Eh CHB EH8 HH KB0 EN).
  Qed.
End DrainA.
