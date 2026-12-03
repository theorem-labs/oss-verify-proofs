(*                         (                         ;             ): D17b/DUA/Tr2/Sp/A_frame_hdrF.v =        's D17b/DUA/Sp/A_frame_hdrF.v
   relabelled to the r2 ASan pin by symbol plus offset (                         +             ) with: the UBSan-image imports
   U_fetch / U_frame_hdr replaced by      's                            (the one r2 copy of the frame header model,    ) and a
   local fetch_pre (U_fetch.v:41,    ); A_u16 -> its r2 port D17b/DUA/Tr2/A_u16; the 11-15 bound on lo -> AddrA.img_hi.
   dsl_frame_hdr is EXACT/RELOC 11-15 -> r2. Speed (    ), proof only: the walk's six exits share one tail from
   A_DSL_FRAME_HDR + 0x1a0, now the lemma A_frame_hdr_tail (was the Ltac ftail run six times). *)
(* reloc14 f9be0311e94bb054a6b1cc8703b49b5c *)
(*            ((e) the ASan spine, r0,           ): dsl_frame_hdr on the dsl ASan image ([a1115], 164 insns) in the
   footprint form; the twin of                    On ASan the header reads are inline (no dsl_fetch calls): each V
   field and each payload byte is read after its shadow byte is checked. The pure function is U's (frame_hdr_fun,
   hdr_post_vmc). The shadow premises are A_u16F's: V's first 40 bytes (5 zero shadow bytes) and the payload's NP
   zero shadow bytes (the input block holds whole granules, SpineStmtA r1). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_frame_hdr.   (* r2: frame_hdr_fun / hbyte / hdr_* / hdr_post_vmc: plain's r2 copy of the 11-15 U_frame_hdr text (     the one copy) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: StepF's zstep and the evtF branch tactics *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** 11-15 D17b/DU/Sp/U_fetch.v:41, word for word (   ): what the header reads need of V and the payload *)
Definition fetch_pre (vA : Z) (v : vmc) (payload : list byte) : Prop :=
  vmc_wf v /\ vA mod 8 = 0 /\ 0 < vA /\ vA + VSIZE <= 2^64
  /\ Z.of_nat (length payload) = mv_prog_len v /\ mv_pc v <= mv_prog_len v
  /\ 0 < mv_prog v /\ (mv_prog v + mv_prog_len v <= vA \/ vA + VSIZE <= mv_prog v).

Definition A_DSL_FRAME_HDR : Z := AddrA.f_dsl_frame_hdr.

Lemma shr3_8 : forall x, x mod 8 = 0 -> 0 <= x -> Z.shiftr (x + 8) 3 = Z.shiftr x 3 + 1.
Proof. intros x Hm Hx. exact (shr3_add x 1 Hm Hx ltac:(lia)). Qed.
Lemma shr3_24 : forall x, x mod 8 = 0 -> 0 <= x -> Z.shiftr (x + 24) 3 = Z.shiftr x 3 + 3.
Proof. intros x Hm Hx. exact (shr3_add x 3 Hm Hx ltac:(lia)). Qed.

Lemma hbyte_lt : forall pl payload pc, pc < pl -> hbyte pl payload pc = (zbyte_at payload pc, pc + 1).
Proof. intros pl payload pc H. unfold hbyte. replace (pc <? pl) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. Qed.
Lemma hbyte_ge : forall pl payload pc, pl <= pc -> hbyte pl payload pc = (0, pc).
Proof. intros pl payload pc H. unfold hbyte. replace (pc <? pl) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. Qed.

(** the escape's two bytes as the machine combines them: (hi << 8) | lo *)
Lemma or_hi_lo : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.shiftl hi 8 mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite Z.mod_small by lia. apply lor_bytes; lia.
Qed.

(** the post: a0 = raw; V's op_off / pc / frame_end set (hdr_post_vmc); ra, sp, s* kept *)
Definition A_frame_hdr_post (x3 x4 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hdr_raw (mv_prog_len v) payload (mv_pc v)))
                 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 40); (sp - 16, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (hdr_post_vmc v payload) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp.

(** walk macros *)
Ltac add0 := repeat match goal with H : context [Z.add ?x 0] |- _ => rewrite (Z.add_0_r x) in H end.
(* a V-shadow check through a register already holding the shadow address: the load, bnez not taken *)
Ltac vck SZV k := shz_rd SZV k; add0; zstep; zstep; if_false.
(* a payload byte at index P: its shadow byte (the load and bnez), then a read fact for the byte itself *)
Ltac pread v payload SZP PB P b :=
  let M1 := fresh "M" in let M2 := fresh "M" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RB := fresh "RB" in
  pose proof (shr3_mono (mv_prog v) (mv_prog v + P) ltac:(lia) ltac:(lia)) as M1;
  pose proof (shr3_mono (mv_prog v + P) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2;
  shz_rd SZP (Z.shiftr (mv_prog v + P) 3 - Z.shiftr (mv_prog v) 3);
  zstep; zstep; if_false;
  destruct (nth_error_in payload P ltac:(lia) ltac:(lia)) as (b & NB & ZB);
  pose proof (u8ro_read psegs _ (mv_prog v) payload P b (wa (mv_prog v + P)) PB NB ltac:(lia) eq_refl) as RB.
Ltac hbyte_lt_by b :=
  rewrite hbyte_lt by lia;
  match goal with Z : zbyte_at _ _ = bv_unsigned b |- _ => rewrite Z end; reflexivity.

(* the close of the tail: the post's equation, frame and V conjuncts *)
Ltac ftail_close v payload RAW FL PF HF :=
  apply evtF_done; unfold A_frame_hdr_post;
  let EH := fresh "EH" in
  assert (EH : hdr_raw (mv_prog_len v) payload (mv_pc v) = RAW) by (unfold hdr_raw; rewrite HF; reflexivity);
  rewrite EH; do 10 eexists; split; [reflexivity|];
  split; [eassumption|]; split; [eassumption|]; split; [eassumption|];
  split; [| split; [eassumption| eassumption]];
  unfold hdr_post_vmc, hdr_pc, hdr_fe; rewrite HF;
  first [ replace (FL <=? mv_prog_len v - PF) with true by (symmetry; apply Z.leb_le; lia)
        | replace (FL <=? mv_prog_len v - PF) with false by (symmetry; apply Z.leb_gt; lia) ];
  vat_close; rewrite ?Z.add_0_r in *; eassumption.

(* the tail from [a1115] at A_DSL_FRAME_HDR + 0x1a0, shared by the walk's six exits: a2 = raw RAW, a3 = flen FL,
   V.pc = PF, V.op_off = pc; frame_end := (FL <= pl - PF ? PF + FL : pl); epilogue. t0, t1, a7 hold what the exit
   left (the post quantifies them). The premises are the walk's context at the exits. *)
Lemma A_frame_hdr_tail : forall (RNG : footprint) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z)
    (m m' : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (NP : nat) (junk : list byte) (RAW FL PF : Z)
    (x1 x3 x4 t0 t1 x7 x8 x9 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  frame_hdr_fun (mv_prog_len v) payload (mv_pc v)
    = (RAW, PF, if FL <=? mv_prog_len v - PF then PF + FL else mv_prog_len v) ->
  0 <= FL < 65536 -> 0 <= PF <= mv_prog_len v ->
  rw_cells psegs m' (sp + -16) [CB 8 (firstn 8 junk); C8 x1] -> stk psegs m' lo (sp + -16) ->
  u8ro psegs m' (Z.shiftr (mv_prog v) 3 + 2147450880) (repeat (Z_to_bv 8 0) NP) ->
  rw_cells psegs m' vA
    [C8 (Z_to_bv 64 (mv_prog v)); C8 (Z_to_bv 64 (mv_prog_len v));
     C8 (Z_to_bv 64 PF); C8 (Z_to_bv 64 (mv_pc v));
     C8 (Z_to_bv 64 (mv_frame_end v)); C8 (Z_to_bv 64 (mv_cfg v));
     C8 (Z_to_bv 64 (mv_cfg_len v)); C4 (Z_to_bv 64 (mv_repeats v));
     C4 (Z_to_bv 64 (mv_terse v)); C8 (Z_to_bv 64 (mv_step_max v));
     C8 (Z_to_bv 64 (mv_budget v)); C8 (Z_to_bv 64 (mv_steps v));
     C8 (Z_to_bv 64 (mv_n_ok v)); C8 (Z_to_bv 64 (mv_n_liberr v));
     C8 (Z_to_bv 64 (mv_n_skip v)); C4 (Z_to_bv 64 (mv_saw_liberr v));
     C4 (Z_to_bv 64 (mv_last_rc v)); C8 (Z_to_bv 64 (mv_n_chk v));
     C8 (Z_to_bv 64 (mv_n_fail v)); C4 (Z_to_bv 64 (mv_failed v));
     C4 (Z_to_bv 64 (mv_alloc_base v)); C8 (Z_to_bv 64 (mv_out_bytes v));
     C8 (Z_to_bv 64 (mv_out_written v)); C8 (Z_to_bv 64 (mv_digest v));
     C8 (Z_to_bv 64 (mv_rng v)); C8 (Z_to_bv 64 (mv_arena v));
     C8 (Z_to_bv 64 (mv_live v)); CB 384 (hbytes (mv_h v));
     C4 (Z_to_bv 64 (mv_bits v)); C4 (Z_to_bv 64 (mv_nbits v));
     CB 64 (mv_scratch v)] ->
  u8ro psegs m' (mv_prog v) payload -> mem_inv psegs m' -> fetch_pre vA v payload ->
  lo + 16 <= sp -> AddrA.img_hi <= lo ->
  u8ro psegs m' (Z.shiftr vA 3 + 2147450880) (repeat (Z_to_bv 8 0) 81) ->
  Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP ->
  0 <= Z.shiftr vA 3 + 2147450880 -> 0 <= Z.shiftr (mv_prog v) 3 + 2147450880 ->
  ((Z.shiftr vA 3 + 2147450880 + 81 <= vA /\ Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= vA)
   \/ (vA + 648 <= Z.shiftr vA 3 + 2147450880 /\ vA + 648 <= Z.shiftr (mv_prog v) 3 + 2147450880)) ->
  Z.shiftr vA 3 + 2147450880 + 81 <= sp + -16 ->
  Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= sp + -16 ->
  (sp <= vA \/ vA + 648 <= sp + -16) -> mv_prog v + mv_prog_len v <= lo ->
  rng RNG (sp + -16) 16 -> rng RNG vA 648 -> rng RNG (mv_prog v) (mv_prog_len v) ->
  rng RNG (Z.shiftr vA 3 + 2147450880) 81 -> rng RNG (Z.shiftr (mv_prog v) 3 + 2147450880) (Z.of_nat NP) ->
  Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81 -> Z.of_nat (length (repeat (Z_to_bv 8 0) NP)) = Z.of_nat NP ->
  vmc_wf v -> vA mod 8 = 0 -> 0 < vA -> vA + 648 <= 2 ^ 64 ->
  Z.of_nat (length payload) = mv_prog_len v -> mv_pc v <= mv_prog_len v -> 0 < mv_prog v ->
  (mv_prog v + mv_prog_len v <= vA \/ vA + 648 <= mv_prog v) ->
  0 <= mv_pc v < 2 ^ 64 -> 0 <= mv_prog_len v < 2 ^ 64 -> 0 <= mv_prog v < 2 ^ 64 ->
  0 <= mv_prog v /\ mv_prog v + Z.of_nat (length payload) <= 2 ^ 64 ->
  munch [(vA + 16, vA + 40); (sp + -16, sp)] m m' -> wmono psegs m m' ->
  evtF psegs RNG (A_frame_hdr_post x3 x4 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
    (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 t0 t1 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 (vA + 16)) (Z_to_bv 64 RAW)
             (Z_to_bv 64 FL) (Z_to_bv 64 2147450880) (Z_to_bv 64 (Z.shiftr vA 3 + 2147450882)) (Z_to_bv 64 (mv_prog_len v))
             a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (A_DSL_FRAME_HDR + 0x1a0)) fc None m' (seg_rom psegs)).
Proof.
  intros until x31. intros HF FLR PFR FR ST SZP V PB MI PRE LO LOI SZV NPB S1 S4 SVR S3 S6 S7 SEPP
    RSTK RV RP RSV RSP HN81 HNP WF AL VP VB PL PCPL PP SEP Rpc Rpl Rpg PBB MU WM.
  unfold A_DSL_FRAME_HDR.
  let pc := eval cbv in (AddrA.f_dsl_frame_hdr + 0x1a0) in change (AddrA.f_dsl_frame_hdr + 0x1a0) with pc.
  vck SZV 2.                                                  (* lbu a5,0(a5) ; bnez *)
  zstep. zstep. zstep.                                        (* ld a1,16(a0) ; sub a5,a6,a1 ; bltu a5,a3 *)
  destruct (Z.leb_spec FL (mv_prog_len v - PF)) as [LEf|LEf].
  - brF_f Kf. clear Kf. zstep.
    zstep. zstep. zstep. rewrite (shr3_32 vA) by lia. vck SZV 4.   (* addi a0,32 ; srli a1 ; add a1 ; lbu ; bnez *)
    zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.      (* sd fe ; mv a0,a2 ; ld ra ; addi sp ; ret *)
    ftail_close v payload RAW FL PF HF.
  - brF_t Kf. clear Kf.
    zstep. zstep. zstep. rewrite (shr3_32 vA) by lia. vck SZV 4.
    zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    ftail_close v payload RAW FL PF HF.
Qed.

(* the call at an exit: HF, the bounds on FL and PF, then the context *)
Ltac ftail HF FR ST SZP V :=
  eapply A_frame_hdr_tail; [exact HF | lia | lia | exact FR | exact ST | exact SZP | exact V | ..]; eassumption.

(** the walk, over raw shadow facts (the statement form is A_frame_hdrF_spec below) *)
Lemma A_frame_hdrF_raw : forall (RNG : footprint) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (NP : nat)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> fetch_pre vA v payload ->
  stk psegs m lo sp -> lo + 16 <= sp -> AddrA.img_hi <= lo ->
  rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR)] -> rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR [C8 (Z_to_bv 64 2147450880)] ->
  (* shadow of the V header [vA, vA + 40): 5 zero bytes; of the program bytes: NP zero bytes *)
  u8ro psegs m (Z.shiftr vA 3 + 2147450880) (repeat (Z_to_bv 8 0) 81) ->
  u8ro psegs m (Z.shiftr (mv_prog v) 3 + 2147450880) (repeat (Z_to_bv 8 0) NP) ->
  Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP ->
  (* the shadow bytes lie apart from V and the stack frame; V apart from the frame *)
  0 <= Z.shiftr vA 3 + 2147450880 -> 0 <= Z.shiftr (mv_prog v) 3 + 2147450880 ->
  ((Z.shiftr vA 3 + 2147450880 + 81 <= vA /\ Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= vA)
   \/ (vA + VSIZE <= Z.shiftr vA 3 + 2147450880 /\ vA + VSIZE <= Z.shiftr (mv_prog v) 3 + 2147450880)) ->
  Z.shiftr vA 3 + 2147450880 + 81 <= sp - 16 ->
  Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= sp - 16 ->
  (sp <= vA \/ vA + VSIZE <= sp - 16) -> mv_prog v + mv_prog_len v <= lo ->
  (* the footprint *)
  rng RNG (sp - 16) 16 -> rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT 8 -> rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR 8 -> rng RNG vA VSIZE ->
  rng RNG (mv_prog v) (mv_prog_len v) ->
  rng RNG (Z.shiftr vA 3 + 2147450880) 81 -> rng RNG (Z.shiftr (mv_prog v) 3 + 2147450880) (Z.of_nat NP) ->
  evtF psegs RNG (A_frame_hdr_post x3 x4 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_DSL_FRAME_HDR) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V PB MI PRE ST LO LOI GOT SHV SZV SZP NPB S1 S4 SVR S3 S6 S7 SEPP
    RSTK RGOT RSHV RV RP RSV RSP.
  assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
  assert (HNP : Z.of_nat (length (repeat (Z_to_bv 8 0) NP)) = Z.of_nat NP) by (rewrite repeat_length; reflexivity).
  pose proof PRE as (WF & AL & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  unfold zu64 in Rpc, Rpl, Rpg.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 40); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  unfold A_DSL_FRAME_HDR. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in GOT, SHV, RGOT, RSHV.
  (* addi sp,-16 ; sd ra ; the shadow base through its .got slot *)
  zstep. carve_frame 16%nat ST. zstep. zstep. zstep. zstep.
  (* shadow(V + 16), shadow(V + 24) *)
  zstep. zstep. zstep. rewrite (shr3_16 vA) by lia. vck SZV 2.
  zstep. zstep. zstep. rewrite (shr3_24 vA) by lia. vck SZV 3.
  (* ld a3,16(a0) [pc] ; addi a2,a0,8 ; srli a6 ; sd a3,24(a0) [op_off := pc] ; add a6 ; shadow(V + 8) *)
  zstep. zstep. zstep. zstep. zstep. rewrite (shr3_8 vA) by lia. vck SZV 1.
  (* ld a6,0(a2) [prog_len] ; bgeu pc, prog_len *)
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_prog_len v)) as [LT0|LT0].
  - brF_f K0. clear K0.
    zstep. zstep. vck SZV 0. vck SZV 2.
    zstep. zstep. zstep. zstep. zstep. zstep.
    pread v payload SZP PB (mv_pc v) b1.
    zstep. zstep.
    assert (H1 : hbyte (mv_prog_len v) payload (mv_pc v) = (bv_unsigned b1, mv_pc v + 1)) by hbyte_lt_by b1.
    (* [a1115]: lbu a3,0(a5) ; bnez ; ld a3,0(a1) [pc1] ; bgeu pc1, pl *)
    vck SZV 2. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v + 1) (mv_prog_len v)) as [LT1|LT1].
    + brF_f K1. clear K1.
      zstep. zstep. vck SZV 0. vck SZV 2.
      zstep. zstep. zstep. zstep. zstep. zstep.
      pread v payload SZP PB (mv_pc v + 1) b2.
      zstep. zstep. zstep.
      assert (H2 : hbyte (mv_prog_len v) payload (mv_pc v + 1) = (bv_unsigned b2, mv_pc v + 1 + 1)) by hbyte_lt_by b2.
      destruct (Z.eqb_spec (bv_unsigned b2) 255) as [E2|E2].
      * brF_f K2. clear K2.
        (* the escape: [a1115]: lbu a3,0(a5) ; bnez ; ld a3,0(a1) [pc2] ; bgeu pc2, pl *)
        vck SZV 2. zstep. zstep.
        pose proof (bv_unsigned_in_range 8 b1) as R1. pose proof (bv_unsigned_in_range 8 b2) as R2.
        unfold bv_modulus in R1, R2. change (2 ^ Z.of_N 8) with 256 in R1, R2.
        destruct (Z.ltb_spec (mv_pc v + 2) (mv_prog_len v)) as [LT2|LT2].
        -- brF_f K3. clear K3.
           vck SZV 0. vck SZV 2.
           zstep. zstep. zstep. zstep. zstep. zstep.
           pread v payload SZP PB (mv_pc v + 2) b3.
           zstep. zstep.
           assert (H3 : hbyte (mv_prog_len v) payload (mv_pc v + 2) = (bv_unsigned b3, mv_pc v + 2 + 1)) by hbyte_lt_by b3.
           pose proof (bv_unsigned_in_range 8 b3) as R3. unfold bv_modulus in R3. change (2 ^ Z.of_N 8) with 256 in R3.
           (* [a1115]: lbu a3,0(a5) ; bnez ; ld a3,0(a1) [pc3] ; bgeu pc3, pl *)
           vck SZV 2. zstep. zstep.
           destruct (Z.ltb_spec (mv_pc v + 3) (mv_prog_len v)) as [LT3|LT3].
           ++ brF_f K4. clear K4.
              vck SZV 0. vck SZV 2.
              zstep. zstep. zstep. zstep. zstep. zstep.
              pread v payload SZP PB (mv_pc v + 3) b4.
              pose proof (bv_unsigned_in_range 8 b4) as R4. unfold bv_modulus in R4. change (2 ^ Z.of_N 8) with 256 in R4.
              zstep. zstep. zstep. zstep.
              rewrite (or_hi_lo (bv_unsigned b3) (bv_unsigned b4)) by lia.
              assert (H4 : hbyte (mv_prog_len v) payload (mv_pc v + 3) = (bv_unsigned b4, mv_pc v + 3 + 1)) by hbyte_lt_by b4.
              assert (HF : frame_hdr_fun (mv_prog_len v) payload (mv_pc v)
                           = (bv_unsigned b1, mv_pc v + 4,
                              if bv_unsigned b3 + 256 * bv_unsigned b4 <=? mv_prog_len v - (mv_pc v + 4)
                              then mv_pc v + 4 + (bv_unsigned b3 + 256 * bv_unsigned b4) else mv_prog_len v))
                by (unfold frame_hdr_fun; rewrite H1, H2, E2; cbn [Z.eqb Pos.eqb];
                    replace (mv_pc v + 1 + 1) with (mv_pc v + 2) by lia; rewrite H3; replace (mv_pc v + 2 + 1) with (mv_pc v + 3) by lia;
                    rewrite H4; replace (mv_pc v + 3 + 1) with (mv_pc v + 4) by lia; reflexivity).
              ftail HF FR ST SZP V.
           ++ brF_t K4. clear K4. zstep. zstep.
              rewrite ?Z.lor_0_l.
              assert (H4 : hbyte (mv_prog_len v) payload (mv_pc v + 3) = (0, mv_pc v + 3)) by (apply hbyte_ge; lia).
              assert (HF : frame_hdr_fun (mv_prog_len v) payload (mv_pc v)
                           = (bv_unsigned b1, mv_pc v + 3,
                              if bv_unsigned b3 <=? mv_prog_len v - (mv_pc v + 3) then mv_pc v + 3 + bv_unsigned b3 else mv_prog_len v))
                by (unfold frame_hdr_fun; rewrite H1, H2, E2; cbn [Z.eqb Pos.eqb];
                    replace (mv_pc v + 1 + 1) with (mv_pc v + 2) by lia; rewrite H3; replace (mv_pc v + 2 + 1) with (mv_pc v + 3) by lia;
                    rewrite H4; replace (bv_unsigned b3 + 256 * 0) with (bv_unsigned b3) by lia; reflexivity).
              ftail HF FR ST SZP V.
        -- brF_t K3. clear K3. zstep.
           assert (H3 : hbyte (mv_prog_len v) payload (mv_pc v + 2) = (0, mv_pc v + 2)) by (apply hbyte_ge; lia).
           (* [a1115]: pc3 = pc2 >= pl *)
           vck SZV 2. zstep. zstep. brF_t K4. clear K4. zstep. zstep.
           rewrite ?Z.lor_0_l.
           assert (HF : frame_hdr_fun (mv_prog_len v) payload (mv_pc v)
                        = (bv_unsigned b1, mv_pc v + 2,
                           if 0 <=? mv_prog_len v - (mv_pc v + 2) then mv_pc v + 2 + 0 else mv_prog_len v))
             by (unfold frame_hdr_fun; rewrite H1, H2, E2; cbn [Z.eqb Pos.eqb];
                 replace (mv_pc v + 1 + 1) with (mv_pc v + 2) by lia; rewrite H3, H3; reflexivity).
           ftail HF FR ST SZP V.
      * brF_t K2. clear K2.
        assert (HF : frame_hdr_fun (mv_prog_len v) payload (mv_pc v)
                     = (bv_unsigned b1, mv_pc v + 2,
                        if bv_unsigned b2 <=? mv_prog_len v - (mv_pc v + 2) then mv_pc v + 2 + bv_unsigned b2 else mv_prog_len v))
          by (unfold frame_hdr_fun; rewrite H1, H2; replace (bv_unsigned b2 =? 255) with false by (symmetry; apply Z.eqb_neq; exact E2);
              replace (mv_pc v + 1 + 1) with (mv_pc v + 2) by lia; reflexivity).
        pose proof (bv_unsigned_in_range 8 b2) as R2. unfold bv_modulus in R2. change (2 ^ Z.of_N 8) with 256 in R2.
        ftail HF FR ST SZP V.
    + brF_t K1. clear K1. zstep. zstep.
      assert (H2 : hbyte (mv_prog_len v) payload (mv_pc v + 1) = (0, mv_pc v + 1)) by (apply hbyte_ge; lia).
      assert (HF : frame_hdr_fun (mv_prog_len v) payload (mv_pc v)
                   = (bv_unsigned b1, mv_pc v + 1, if 0 <=? mv_prog_len v - (mv_pc v + 1) then mv_pc v + 1 + 0 else mv_prog_len v))
        by (unfold frame_hdr_fun; rewrite H1, H2; reflexivity).
      ftail HF FR ST SZP V.
  - brF_t K0. clear K0. zstep.
    assert (H1 : hbyte (mv_prog_len v) payload (mv_pc v) = (0, mv_pc v)) by (apply hbyte_ge; lia).
    (* [a1115]: pc1 = pc >= pl: lenb = 0 *)
    vck SZV 2. zstep. zstep. brF_t K1. clear K1. zstep. zstep.
    assert (HF : frame_hdr_fun (mv_prog_len v) payload (mv_pc v)
                 = (0, mv_pc v, if 0 <=? mv_prog_len v - mv_pc v then mv_pc v + 0 else mv_prog_len v))
      by (unfold frame_hdr_fun; rewrite H1, H1; reflexivity).
    ftail HF FR ST SZP V.
Qed.

(** ** The statement form: DUA/Sp/A_u16f r2's premises (the payload's shadow all zero: the input block holds whole
    granules), and its post's shadow conjuncts *)
Definition A_frame_hdr_postA (x3 x4 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hdr_raw (mv_prog_len v) payload (mv_pc v)))
                 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 40); (sp - 16, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (hdr_post_vmc v payload) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp
    /\ shbase_ok psegs m' /\ shz0 psegs m' vA VSIZE /\ shz0 psegs m' (mv_prog v) (mv_prog_len v).

Section FHA.
  Context {rc : runConstT}.

  Lemma A_frame_hdrF_spec : forall (RNG : footprint) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> fetch_pre vA v payload ->
    stk psegs m lo sp -> lo + 16 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz0 psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrA.img_hi <= vA ->
    rng RNG lo (sp - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegs RNG (A_frame_hdr_postA x3 x4 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_FRAME_HDR) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV0 SZP0 RV RP VIM FSTK FIMG FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof SHB0 as [GOT SHV].
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV0 as SZV. pose proof SZP0 as SZP.
    unfold shz0 in SZV, SZP. rewrite N81 in SZV. unfold shadow_of, SHB in SZV, SZP.
    rewrite N81 in FVS. unfold shadow_of, SHB in FVS, FPS. change (Z.of_nat 81) with 81 in FVS.
    set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
    assert (NBv : Z.of_nat NP = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1).
    { unfold NP, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id; [reflexivity|]. Z.div_mod_to_equations. lia. }
    assert (G : forall x, 0 <= x -> Z.shiftr x 3 = x / 8) by (intros x Hx; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    eapply evtF_mono.
    - apply (A_frame_hdrF_raw RNG sp vA v payload lo m F fc NP); try assumption.
      all: try first [ match goal with H : rng _ _ _ |- rng _ _ _ => apply (rng_sub' _ _ _ _ _ H); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR; lia end
                 | (pose proof ATOP_lo; lia)
                 | (unfold VSIZE; rewrite ?G by lia; rewrite ?NBv; unfold amem_rng, SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia) ].
    - intros ms' (y5 & y6 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & -> & MU & WM & MI' & V' & PB' & ST' ).
      assert (SEPW : forall x, (Z.shiftr vA 3 + 2147450880 <= x < Z.shiftr vA 3 + 2147450880 + 81
                                 \/ Z.shiftr (mv_prog v) 3 + 2147450880 <= x < Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP
                                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT + 8 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR + 8)
                               -> outside [(vA + 16, vA + 40); (sp - 16, sp)] x).
      { intros x Hx. cbn. rewrite !G in Hx by lia. rewrite NBv in Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in Hx.
        unfold amem_rng, SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
      exists y5, y6, y11, y12, y13, y14, y15, y16, y17, m'.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
      split; [exact V'|]. split; [exact PB'|]. split; [exact ST'|].
      split; [split|split].
      + eapply rw_cells_munch; [exact GOT| exact MU|]. intros x Hx. apply SEPW. cbn in Hx. lia.
      + eapply rw_cells_munch; [exact SHV| exact MU|]. intros x Hx. apply SEPW. cbn in Hx. lia.
      + unfold shz0, VSIZE. rewrite N81. unfold shadow_of, SHB. eapply bytes_at_munch; [exact SZV| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. apply SEPW. lia.
      + unfold shz0. fold NP. unfold shadow_of, SHB. eapply bytes_at_munch; [exact SZP| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. apply SEPW. lia.
  Qed.
End FHA.
