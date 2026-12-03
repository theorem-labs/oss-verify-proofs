(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_hcrcA.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* B twin (unit-d,           ;           s2(c)):                             (a copy of        's                 ) over                          , md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                         md5                                 ; global table                     (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* unit-d            (header row 3, route (S)+(Z),           s1): inflate's HCRC arm on the RT-both image
   (compress_roundtrip_full_fuzzer_both, listing                                       ), at PATGz, over             's
   n = 0-merged W5BD/AI clones and the J-level states of unit-d's Zg_infl_hdrJA. A's W5AD/AI text (above) is the plan;
   the B code differs, so the proof body is B's own. The statement is arm_stmtzA.
   -        : flags (slot 448) and its shadow, lwu, FHCRC (flags & 0x200): off -> the              (hcrcB_skip);
   - on: NEEDBITS 16 (hcrcB_nbh): bits > 15 ->         and the join; else the loop         (hcrcB_loop: UBSan's pointer
     check        , the input byte's shadow, the pull; the dry leave         ->         -> PC_LEAVE);
   - the join         (hcrcB_check): wrap (slot 400) & 4, the check's (slot 352) low 16 bits against hold: a mismatch is
     BAD at         (strm->msg        , mode BAD, slot 536 := next, dispatch); a match is INITBITS, slot 536 := next, the
     tail;
   - the              (hcrcB_tail): head's shadow (t4), head NULL, crc32(0, Z_NULL, 0) (CrcB_wrap.crc32_null_specA),
     check := 0 and strm->adler := 0 with their shadows, ra := Fr (slot 408), mode := TYPE, the dispatch.
   COMMENT's fall-through enters at         through hcrcB_core (ILOOPhJ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_gzh_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsLA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_hbufA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_hdrJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_crc32_ifaceB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzCrcA.CrcB_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation wz := (Z_to_bv 64).
Local Notation pullr := RefInflateArmLib.pullr.
Import Z_infl_c_pure.
(* B twin (unit-d,           ;           s2(c)):                             (a copy of        's                 ) over                                                                         , md5                                  *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_lvkitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_zriA.

(*             's zrun_to (                                    ), with zs as its step (the snippet's own advice) *)
Ltac zrun_to t :=
  let t' := eval vm_compute in t in
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) => tryif constr_eq pc t' then fail else zs
          | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | if_false ]
          end).

(** IMEMJ after stores: ma_close_common with IMEMJ_intro and the J frame's 9 existentials (top level, so the arms that
    fall into HCRC use it too) *)
Ltac ma_close_imemJB RT AF m c :=
  lazymatch goal with |- IMEMJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMJ_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 8 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.

Section B_HCRC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** RT-both's HCRC (       ; B listing                                       ): flags at slot 448's &state->flags,
    FHCRC off -> the             ; else NEEDBITS 16: bits > 15 ->        , else the loop         (have in a3, the
    next pointer in a1 / a7, bits in t0 / a4, the hold in s8, the loop's start have / bits in a0 / t3; UBSan's
    pointer check at        ; the dry leave         ->        ), its join         *)
Definition PC_HC_L : Z := 0xa4018.
Definition PC_HC_P : Z := 0xa4044.
Definition PC_HC_J : Z := 0xa408c.
Definition PC_HC_T : Z := 0xa40e0.

(** the loop's registers (B; lengthB_loop's LNL with have in a3 / bits copy in a4 / start have, bits in a0 / t3) *)
Definition HCL (X : ictx) (r0 r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3) /\ h28 q = wz (ir_bits r0) /\ h10 q = wz (ir_have r0)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h17 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h5 q = wz (ir_bits r) /\ h14 q = wz (ir_bits r) /\ h13 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).

(** at the join        : the next pointer in a5, have in a3, bits in t0 / a4, the hold in s8 *)
Definition HCQ (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3) /\ h15 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h5 q = wz (ir_bits r1) /\ h14 q = wz (ir_bits r1) /\ h13 q = wz (ir_have r1) /\ h23 q = wz (ir_hold r1).

Lemma hcrcB_loop : forall f X s c r0 r Σ q ms,
  ILOOPhJ RT X (mkW s c r0) Σ PC_HC_L q ms -> HCL X r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) -> Z.of_nat (length (ix_rest0 X)) < 2^31 ->
  is_wbits s = ix_wb X -> (is_window_blk s <> None -> ix_hasw X = true) ->
  ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt asegs (NBGkJ RT X Σ s c (NEEDBITS_k f 16 (mkW s c r)) PC_HC_J (HCQ X)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HPL0 HAV0 HB0 Pin Pin1 Pout Pout1 Pwb Pwin HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  apply (id : _ -> hide _) in Pwin.
  destruct HL as (m & -> & HMEM & HA). unfold HCL in HQ. hred_in HQ.
  destruct HQ as (E1 & E29 & E28 & E10 & E11 & E17 & E5 & E14 & E13 & E23). subst. hred.
  pose proof HMEM as ((v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl [(ix_spb X, ix_spb X + 568)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (WCF : wclient [(ix_spb X, ix_spb X + 568)] (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X))
    by (intros lo hi x [E|[]] Hx; exact (wclient_Wf RT X Σ XO HS lo hi x (or_introl E) Hx)).
  assert (AM : forall m', munch [(ix_spb X, ix_spb X + 568)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' [(ix_spb X, ix_spb X + 568)] (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact WCF]. }
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  assert (HWBl : is_window_blk s <> None -> is_wbits s = ix_wb X) by (intros _; exact Pwb).
  zhide. unfold PC_HC_L.
  zs. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f 16 s c r) by lia.
      zrun_to PC_LEAVE.
      rewrite ?(stub_zx32 (ir_have r0)) in FRM by lia. rewrite ?(stub_zx32 (ir_have r0)) by lia. rewrite ?(stub_shl3 (ir_have r0)) in FRM. rewrite ?(stub_shl3 (ir_have r0)).
      unfold hide in Pwin. unfold hide in RH.
      apply evt_done. right. exists r. split; [reflexivity|].
      rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
      replace (il_NI (ix_L X) + ir_next r0 + ir_have r0) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
      lv_close_imeml RT AF m c.
      all: ireg. }
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
  pose proof (pulled_trans r0 r (pullr c r) HB0 HPL0 HPL1) as HPL01.
  pose proof (Zg_infl_defs.pulled_eqs r0 (pullr c r) HPL01) as (Qp1 & Ql1 & Qi1 & Qo1 & Qr1).
  apply (id : _ -> hide _) in RH.
  zs. zs. zs. br_true. zs.
  destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y5 y15 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_HC_P) fc rv mm ro)) end).
  { intros y5 y15. unfold PC_HC_P. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia. rewrite ?swrap32_small by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia. unfold hide in RH. unfold hide in Pwin.
      eapply IH; [ eapply ILOOPhJ_intro; try reflexivity; [exact HMEM| exact HA]
                 | unfold HCL; hred; rewrite E1, E2, E5, E6; repeat split; ireg
                 | exact XO | exact HS | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact Pin | exact Pin1 | exact Pout | exact Pout1 | exact Pwb | exact Pwin
                 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 16 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPkJ_intro; try reflexivity; [| exact HA].
         eapply IMEMKJ_regs; [apply IMEMKJ_of_IMEMJ; exact HMEM| exact Qi1| exact Qo1| exact Qr1| exact Qp1| exact Ql1].
      -- unfold hide in RH. unfold HCQ. hred. rewrite E1, E2, E5, E6. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

(** HCRC's entry         with FHCRC on: the flags (slot 448, its shadow), then NEEDBITS 16: bits > 15 ->        
    (next to a5, have to a3, bits to a4) and the join; else        's moves into hcrcB_loop *)
Lemma hcrcB_nbh : forall X s c r Σ q ms,
  ILOOPhJ RT X (mkW s c r) Σ PC_HCRC q ms -> hhome X r q -> h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> Zg_infl_defs.GZF (is_flags s) -> Z.land (is_flags s) 512 <> 0 ->
  evt asegs (NBGkJ RT X Σ s c (NEEDBITS 16 (mkW s c r)) PC_HC_J (HCQ X)) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH E29 XO HS HREGS HP GZF F1.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & _).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h29] in E29.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : 0 <= ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (GZ : 0 < is_flags s < 65536) by exact (proj1 GZF).
  assert (EZ : bv_unsigned (zx32 (wz (is_flags s))) = is_flags s).
  { unfold zx32. rewrite (unsigned_lit (is_flags s)) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. }
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_HCRC.
  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. rewrite ?EZ. br_false.
  zs. zs. br_cases K.
  - (* bits > 15:        , straight to the join *)
    rewrite (Zg_infl_defs.NB_top), (Zg_infl_defs.NB_done 8 16 s c r) by lia.
    zs. zs. zs.
    apply evt_done. left. eexists r, _. split; [reflexivity| split].
    + eapply ILOOPkJ_intro; try reflexivity; [apply IMEMKJ_of_IMEMJ; exact HMEM| exact HA].
    + unfold HCQ. hred. repeat split; first [reflexivity| ireg].
  - (* bits <= 15:        's moves into the loop *)
    zs. zs. zs. zs. zs. zs. zs.
    rewrite Zg_infl_defs.NB_top. unfold hide in RH.
    eapply (hcrcB_loop 8%nat X s c r r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPhJ_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold HCL; hred; repeat split; first [reflexivity| ireg]
      | exact XO | exact HS | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia
      | exact Pin | exact Pin1 | exact Pout | exact Pout1 | exact Pwb | exact Pwin | lia
      | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

(** the tail's write set: the crc32 callee's stack and the frame, the stream (strm->adler), the state (check, mode) *)
Definition hc_WB (X : ictx) : list ivl :=
  [(ix_lo X, ix_spb X + 568); (il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + 168)].
Lemma hc_WB_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (hc_WB X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. destruct (xo_sf _ XO) as (INf & F1 & F2). unfold hc_WB.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists (ix_sf X), (ix_sk X); rewrite FRS; unfold ix_frames; split; [right; exact INf| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

(** the both lineage's bk_ok across HCRC's check / mode change (bkmax is 1050 at HCRC and at TYPE) *)
Lemma bk_ok_hcB : forall s v m, bk_ok s -> bkmax (is_mode s) = 1050 -> bkmax m = 1050 -> bk_ok (iset_mode (iset_check s v) m).
Proof. intros s v m (H1 & H2) E1 E2. unfold bk_ok. cbn [is_back is_mode iset_mode iset_check]. rewrite E2. rewrite E1 in H2. lia. Qed.



(** at the              (from the skip and from the check): t4 the head's shadow index, t0 the bits, a7 the have,
    s8 the hold; the frame is exact (IMEMJ) *)
Definition HCT (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3) /\ h5 q = wz (ir_bits r) /\ h17 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).

(**        : the head's shadow, head NULL (PATGz), crc32(0, NULL, 0) at        , check := 0 (slot 352), strm->adler := 0
    (slot 336), ra := Fr (slot 408), mode := TYPE (16209 - 18), dispatch *)
Lemma hcrcB_tail : forall X s c r Σ q ms,
  ILOOPhJ RT X (mkW s c r) Σ PC_HC_T q ms -> HCT X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC -> Zg_infl_defs.GZF (is_flags s) ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (hc_ok s c r) ms' /\ LINV X (wof (hc_ok s c r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM GZ.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  destruct HL as (m & -> & HMEM & HA).
  unfold HCT in HQ. hred_in HQ. destruct HQ as (E29 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *. clear HMEM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear Rin PHW PFB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hc_WB X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hc_WB X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hc_WB X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hc_WB_client X Σ XO HS)]. }
  unfold hc_WB in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  unfold hc_ok.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
  unfold apart in XOS, XIS. ix_sepS XO.
  zhide.
  unfold PC_HC_T.
  zrun_to 0xa4100. zs. rewrite ?Phd. if_true.
  zrun_to 0x96d40.
  eapply evt_cut.
  { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      apply (CrcB_wrap.crc32_null_specA RT AF Σ (ix_lo X));
      [ assumption
      | exact (AM mc MU WM)
      | rewrite SP0; lia
      | rewrite EUB; first [exact STK| eapply stk_wmono'; [exact STK| exact WM]]
      | rewrite EUB; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBGzCrcB.CrcB_kit.ZB_CRC32Z_STACK; lia
      | rewrite EUB; unfold USTACK_TOP; lia
      | reflexivity ] end. }
  cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MUa & WMa & MI1 & STK1).
  rewrite EUB in MUa, STK1.
  rewrite (ret_pc_even 0xa4164) by lia.
  lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc m1 MUa WMa end. clear MUa WMa.
  zrun_to PC_DISPATCH.
  unfold icrc32_init.
  clear SEPNI SEPNO XOS XIS XSEP.
  apply evt_done. split.
  + cbn [IPOSTJ]. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    ma_close_imemJB RT AF m c.
  + cbn [wof]. unfold hide in Pisr. left. apply PATG_of_P.
    * eapply Zg_infl_defs.PATG_of_PATGz; [exact HPz| reflexivity| reflexivity| reflexivity
        | right; split; [exact GZ| cbn; lia]| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.
    * cbn [w_s]. apply bk_ok_hcB; [exact HBK| rewrite HM; reflexivity| reflexivity].
Qed.

Lemma zx8_litB : forall z, 0 <= z < 2^64 -> bv_unsigned (zx8 (Z_to_bv 64 z)) = z mod 2^8.
Proof.
  intros z Hz. unfold zx8. rewrite (unsigned_lit z) by lia.
  pose proof (Z.mod_pos_bound z (2^8) ltac:(lia)). apply unsigned_lit. lia.
Qed.
Lemma zx16_litB : forall z, 0 <= z < 2^64 -> bv_unsigned (zx16 (Z_to_bv 64 z)) = z mod 2^16.
Proof.
  intros z Hz. unfold zx16. rewrite (unsigned_lit z) by lia.
  pose proof (Z.mod_pos_bound z (2^16) ltac:(lia)). apply unsigned_lit. lia.
Qed.

(** the arm's result after its NEEDBITS 16 ran (A's hc_resA, at B) *)
Definition hc_resB (s : inflate_state) (c : icall) (r1 : iregs) : ares unit :=
  if negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_check s) 65535)
  then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1)
  else hc_ok s c (irset_bits (irset_hold r1 0) 0).

Lemma arm_HCRC_resB : forall s c r r1, Z.land (is_flags s) 512 <> 0 -> NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_HCRC (mkW s c r) = hc_resB s c r1.
Proof.
  intros s c r r1 Hf HN. unfold hc_resB.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 4) 0) as [W|W]; [cbn [negb andb]; apply arm_HCRC_ok_run; [exact Hf| exact HN| left; exact W]|].
  destruct (Z.eqb_spec (ir_hold r1) (Z.land (is_check s) 65535)) as [K|K]; cbn [negb andb].
  - apply arm_HCRC_ok_run; [exact Hf| exact HN| right; exact K].
  - apply arm_HCRC_bad; assumption.
Qed.

(** the both lineage's bk_ok across a header mode change (bkmax is 1050 at every header mode) *)
Lemma bk_ok_modeB : forall s m, bk_ok s -> bkmax (is_mode s) = 1050 -> bkmax m = 1050 -> bk_ok (iset_mode s m).
Proof. intros s m (H1 & H2) E1 E2. unfold bk_ok. cbn [is_back is_mode iset_mode]. rewrite E2. rewrite E1 in H2. lia. Qed.

(** the join        : wrap & 4 (slot 400) on (wrap 6 / 7), the check's low 16 bits (slot 352) against hold; a mismatch
    goes to BAD at         (strm->msg, mode := BAD, slot 536 := next, dispatch), a match to INITBITS, slot 536 := next,
    a7 := have and the tail *)
Lemma hcrcB_check : forall X s c r Σ q ms,
  ILOOPkJ RT X (mkW s c r) Σ PC_HC_J q ms -> HCQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC -> Zg_infl_defs.GZF (is_flags s) ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (hc_resB s c r) ms' /\ LINV X (wof (hc_resB s c r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM GZ.
  pose proof XO as XO0.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  destruct HL as (m & -> & HMEM & HA).
  unfold HCQ in HQ. hred_in HQ. destruct HQ as (E1 & E29 & E15 & E5 & E14 & E13 & E23). subst. hred.
  pose proof HMEM as ((r0 & v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|E]; rewrite E; reflexivity).
  assert (ET2 : is_check s mod 2 ^ 16 = Z.land (is_check s) 65535).
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. }
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear Rin PHW PFB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
  unfold apart in XOS, XIS. ix_sepS XO.
  unfold hc_resB. rewrite W4. change (negb (4 =? 0)) with true. cbn [andb].
  zhide.
  unfold PC_HC_J.
  zrun_to 0xa40a4.
  rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD.
  zs. rewrite ?zx8_litB by lia. rewrite ?(Z.mod_small (is_wrap s) (2^8)) by lia. rewrite ?W4. zs.
  if_false.
  zrun_to 0xa40c8.
  rd_subA GA 40%nat 0%nat 2%nat. zs. clear RD.
  zs. br_cases K; rewrite ?zx16_litB in K by lia.
  - (* a mismatch: BAD at         *)
    replace (ir_hold r =? Z.land (is_check s) 65535) with false by (symmetry; apply Z.eqb_neq; rewrite <- ET2; exact K).
    cbn [negb andb].
    zrun_to PC_DISPATCH.
    clear SEPNI SEPNO XOS XIS XSEP.
    apply evt_done. split.
    + cbn [IPOSTJ]. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      ma_close_imemJB RT AF m c.
    + cbn [wof]. unfold hide in Pisr. right; right. split.
      * eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| right; reflexivity
          | right; left; reflexivity| exact P6| reflexivity..| exact Pisr].
      * cbn [w_s]. apply bk_ok_modeB; [exact HBK| rewrite HM; reflexivity| reflexivity].
  - (* a match: INITBITS, slot 536 := next, a7 := have, the              *)
    replace (ir_hold r =? Z.land (is_check s) 65535) with true by (symmetry; apply Z.eqb_eq; rewrite <- ET2; exact K).
    cbn [negb andb].
    assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
    { clear - HREGS. destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & Rli & Rlo).
      unfold REGS, HB. ired. change (2 ^ 0) with 1.
      split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
      split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
    zrun_to PC_HC_T.
    clear SEPNI SEPNO XOS XIS XSEP.
    eapply (hcrcB_tail X s c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPhJ_intro; try reflexivity; [| exact (AM _ MU WM)].
      ma_close_imemJB RT AF m c.
    + unfold HCT. hred. repeat split; first [reflexivity| ireg].
    + exact XO0.
    + exact HS.
    + exact REGS0.
    + split; [| exact HBK]. eapply Zg_infl_defs.PATGz_regs; [exact HPz| reflexivity| reflexivity| reflexivity| intros E; rewrite HM in E; discriminate E].
    + exact HM.
    + exact GZ.
Qed.

(** FHCRC off: the flags' test at         goes straight to the tail *)
Lemma hcrcB_skip : forall X s c r Σ q ms,
  ILOOPhJ RT X (mkW s c r) Σ PC_HCRC q ms -> hhome X r q -> h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC -> Zg_infl_defs.GZF (is_flags s) ->
  Z.land (is_flags s) 512 = 0 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (hc_ok s c r) ms' /\ LINV X (wof (hc_ok s c r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH E29 XO HS HREGS HP HM GZ F0.
  pose proof XO as XO0. pose proof GZ as (GZ1 & _).
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h29] in E29.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  assert (EZ : bv_unsigned (zx32 (wz (is_flags s))) = is_flags s).
  { unfold zx32. rewrite (unsigned_lit (is_flags s)) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. }
  zhide.
  unfold PC_HCRC.
  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. rewrite ?EZ. br_true.
  eapply (hcrcB_tail X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPhJ_intro; try reflexivity; [exact HMEM| exact HA]
    | unfold HCT; hred; repeat split; first [reflexivity| ireg]
    | exact XO0 | exact HS | exact HREGS | exact HP | exact HM | exact GZ ].
Qed.

Lemma hcrcB_core : forall X s c r Σ q ms,
  ILOOPhJ RT X (mkW s c r) Σ PC_HCRC q ms -> hhome X r q -> h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_HCRC (mkW s c r)) ms' /\ LINV X (wof (arm_HCRC (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HH E29 XO HS HREGS HP HM.
  pose proof HP as ((_ & _ & _ & _ & P5 & _) & HBK). cbn [w_s w_c w_r] in P5.
  assert (GZ : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [F0|F1].
  - rewrite (arm_HCRC_skip_run s c r F0). exact (hcrcB_skip X s c r Σ q ms HL HH E29 XO HS HREGS HP HM GZ F0).
  - eapply evt_cut; [exact (hcrcB_nbh X s c r Σ q ms HL HH E29 XO HS HREGS HP GZ F1)|].
    intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
    2:{ rewrite (arm_HCRC_leave s c r _ F1 EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right. split; [| exact HBK].
        destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
        eapply Zg_infl_defs.PATGz_pulled; [exact (proj1 HP)| exact HPL| intros E; rewrite HM in E; discriminate E]. }
    rewrite (arm_HCRC_resB s c r r1 F1 EN).
    destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & _).
    assert (HP1 : PATGz X (mkW s c r1)).
    { split; [| exact HBK]. eapply Zg_infl_defs.PATGz_pulled; [exact (proj1 HP)| exact HPL| intros E; rewrite HM in E; discriminate E]. }
    exact (hcrcB_check X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 HM GZ).
Qed.

(** HCRC's arm at B (A's name, the n = 0 names rule) *)
Lemma arm_HCRC_okzA : forall flush, arm_stmtzA RT flush HCRC PC_HCRC arm_HCRC.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  unfold arm_entry in HL.
  destruct (ILOOPh_of_ILOOP RT X (mkW s c r) Σ PC_HCRC _ _ _ _ _ ms HL) as (q & HQ & E10 & E11 & E12 & E26 & E29 & HH).
  exact (hcrcB_core X s c r Σ q ms (ILOOPhJ_of_ILOOPh RT _ _ _ _ _ _ HQ) HH E29 XO HS HREGS HP HM).
Qed.

End B_HCRC.
