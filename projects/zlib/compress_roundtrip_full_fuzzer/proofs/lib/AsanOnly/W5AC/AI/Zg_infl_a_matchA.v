(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14]                     W5AR tree twin of my W5AD edition          (              ). *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_matchA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_matchA.v, source md5
  , mover md5                                  *)
(* reloc-w5rta c539c601ab14600b81247077f6633578 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_a_match.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_MATCH1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_MATCH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_matchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.
Local Notation mc_obn := RefInflateA_MATCH1.mc_obn.
Local Notation mc_src := RefInflateA_MATCH1.mc_src.
Local Notation from_ok := Zg_infl_a_match.from_ok.
Local Notation mtw := Zg_infl_a_match.mtw.

Definition PC_MT_L : Z := 0xa2b24.
Definition PC_MT_P : Z := 0xa2b34.
Definition PC_MT_X : Z := 0xa2b84.

Definition mt_baseA (X : ictx) (from : fromptr) : Z :=
  match from with FWin i => il_Aw (ix_L X) + i | FOut i => il_NO (ix_L X) + i end.

Definition iframeP (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_ret r0 = ir_ret r /\ ir_next r0 = ir_next r)
    /\ rw_cells asegs m (ix_spb X) (iframe_cells X r0 (wz (ir_ret r0)) j0 j112 j512 j520).
Definition IMEMP {ALLOC : allocator} := IMEMg iframeP.
Definition IMEMP_intro {ALLOC : allocator} := IMEMg_intro iframeP.

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac Lia.lia ::=
  first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_clear_big;
  first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
                | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_neg;
                  Zify.zify; xlia Lia.zchecker
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_plain;
                  Zify.zify; xlia Lia.zchecker
                | Zify.zify; xlia Lia.zchecker ] ].
Local Ltac sp_sep :=
  lazymatch goal with
  | XO : ix_ok ?X, XSt : ix_lo ?X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _,
    XNi : (0 < il_NI _ \/ _) /\ _, SEPNI : il_S _ + 112 <= il_NI _ \/ _, SEPNO : il_S _ + 112 <= il_NO _ \/ _,
    XSEP : (il_S _ + 112 <= il_As _ \/ _) /\ _ |- _ =>
      let A1 := fresh "A" in let A2 := fresh "A" in
      pose proof (xo_os _ XO) as A1; pose proof (xo_is _ XO) as A2; hnf in A1; hnf in A2;
      clear - XSt XLay XAs XNo XNi SEPNI SEPNO XSEP A1 A2;
      repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia ]
  end.
Local Ltac islia ::=
  first [ exact I
        | solve [ sp_sep ]
        | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA | isep ] ] ].
Section P.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Definition ILOOPp (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (h26 q) (h27 q) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom asegs)
    /\ IMEMP X w m /\ ART RT Σ m.
Lemma ILOOPp_intro : forall X w Σ pc x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F (fc : fcsr0) m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) -> x21 = wz SHB ->
  IMEMP X w m -> ART RT Σ m ->
  ILOOPp X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILOOPp. eexists. split; [reflexivity| split; assumption]. Qed.
End P.

Ltac ma_close_imemp RT AF m c :=
  lazymatch goal with |- IMEMP ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMP_intro
    ltac:(idtac; lazymatch goal with |- iframeP _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NO _ + ir_put ?rr] =>
          exists (irset_put r' (ir_put rr)); do 4 eexists; split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM] end end end)
  end end.

Section A_MATCHG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition MTL (X : ictx) (r : iregs) (from : fromptr) (n : Z) (j : nat) (q : iscrh) : Prop :=
  h11 q = wz (mt_baseA X from + Z.of_nat j) /\ h14 q = wz (mt_baseA X from + Z.of_nat j)
  /\ h12 q = wz (il_NO (ix_L X) + (ir_put r + Z.of_nat j)) /\ h17 q = wz (il_NO (ix_L X) + (ir_put r + Z.of_nat j))
  /\ h16 q = wz (n - Z.of_nat j) /\ h13 q = wz n /\ h15 q = wz (Z.shiftr (il_As (ix_L X) + 108) 3 + SHB)
  /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108) /\ h28 q = wz (il_As (ix_L X) + 28)
  /\ h19 q = wz (ir_bits r) /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h29 q = wz (ir_left r)
  /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h1 q = wz (il_As (ix_L X) + 8).
(* [A14]                    (the DIST half): no h7 in MTL / MTX.  1.4's copy loop checks the destination's shadow
   granule with t2 as its temp (                     ; 1.3.1 used ra, which 1.4 keeps at &mode), so t2 holds no home
   inside the loop;         reloads it from frame slot 480 before DISPATCH.  And h1: ra stays &mode through the loop,
   and the tail stores the mode through it (                     ). *)

Definition MTX (X : ictx) (r : iregs) (n : Z) (q : iscrh) : Prop :=
  h6 q = wz (il_NO (ix_L X) + (ir_put r + n)) /\ h13 q = wz n /\ h15 q = wz (Z.shiftr (il_As (ix_L X) + 108) 3 + SHB)
  /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108) /\ h28 q = wz (il_As (ix_L X) + 28)
  /\ h19 q = wz (ir_bits r) /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h29 q = wz (ir_left r)
  /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h1 q = wz (il_As (ix_L X) + 8).

Lemma mtG_loop : forall k X s1 c r from n j Σ q ms,
  ILOOPp RT X (mtw s1 c r from j) Σ PC_MT_L q ms -> MTL X r from n j q ->
  ix_ok X -> IΣ RT X Σ -> (is_window_blk s1 <> None -> ix_hasw X = true) ->
  0 <= ir_put r -> ir_put r + n <= arr_len (ic_outbuf c) -> arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) -> n < 2^31 ->
  0 <= arr_len (ix_input X) -> 0 <= ir_next r ->
  from_ok (is_window s1) (ic_outbuf c) (ir_put r) n from ->
  match from with FWin _ => is_window_blk s1 <> None /\ arr_len (is_window s1) = (iwsz s1) | FOut _ => True end ->
  (forall t, 0 <= t < ir_put r -> 0 <= arr_get (ic_outbuf c) t < 256) ->
  Z.of_nat j + Z.of_nat k = n -> (0 < k)%nat ->
  is_wbits s1 = ix_wb X ->   (* [N4a] *)
  evt asegs (fun ms' => exists q', ILOOPp RT X (mtw s1 c r from (Z.to_nat n)) Σ PC_MT_X q' ms' /\ MTX X r n q') ms.
Proof.
  induction k as [|k IH]; intros X s1 c r from n j Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS Pwin Rp Rpn Pout Rn31 LIN0 RNX FOK FW TOB Hjk Hk HWBX; [lia|].
  destruct HL as (m & -> & HMEM & HA). unfold MTL in HQ. hred_in HQ.
  destruct HQ as (E11 & E14 & E12 & E17 & E16 & E13 & E15 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29 & E26 & E1).
  subst x11 x14 x12 x17 x16 x13 x15 x10 x30 x31 x28 x19 x27 x20 x29 x26 x1. hred.
  unfold Zg_infl_a_match.mtw in HMEM.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fret & Fnext) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fret, Fnext in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *. ired_in OUT. ired_in FRM. ired_in ZS. ired_in CPA.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  set (put0 := ir_put r) in *. set (ob := ic_outbuf c) in *. set (win := is_window s1) in *.
  set (obj := mc_obn win ob put0 from j) in *.
  pose proof (RefInflateA_MATCH1.mc_obn_len win ob put0 from j) as LOBJ. fold obj in LOBJ.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c obj) (put0 + Z.of_nat j) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB.
  apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (Zg_infl_a_match.mc_src_typed win ob put0 n from (Z.of_nat j) FOK TOB ltac:(lia)) as RV.
  set (v := mc_src win ob put0 from (Z.of_nat j)) in *.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS. ired_in ZS.

  assert (SRC : exists pp kk, acc asegs m pp kk /\ 0 < pp /\ pp + kk <= rt_sp0 RT Σ - STACK_WIN /\ pp <= mt_baseA X from + Z.of_nat j /\ mt_baseA X from + Z.of_nat j + 1 <= pp + kk).
  { destruct from as [i|i]; cbn [mt_baseA Zg_infl_a_match.from_ok] in FOK |- *.
    - destruct FW as [NWB LW]. unfold iwsz in LW. rewrite HWBX in LW. exists (il_Aw (ix_L X)), (2 ^ ix_wb X).   (* [N4a] *)
      pose proof (ix_win_live RT X Σ XO HS (Pwin NWB)) as INw. pose proof (af_live_range RT AF Σ m _ _ HA INw) as (W1 & W2 & _).
      split; [exact (proj2 (af_acc_live RT AF Σ m _ _ HA INw))| lia].
    - (* n = 0: the room's home is a live chunk or a caller's frame slot *)
      destruct (ix_out_home RT AF X Σ m XO HS HA CPA) as (q & l & Hq1 & Hq2 & _ & ACq & R1 & R2 & _). exists q, l. split; [exact ACq| lia]. }
  destruct SRC as (pp & kk & ACC & Hr1 & Hr2 & Hp1 & Hp2).
  destruct (ACC (mt_baseA X from + Z.of_nat j - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (mt_baseA X from + Z.of_nat j - pp)) with (mt_baseA X from + Z.of_nat j) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  assert (RSRC : 0 < mt_baseA X from + Z.of_nat j /\ mt_baseA X from + Z.of_nat j + 1 < 2^47).
  { rewrite SP0 in *. lia. }
  pose proof (u8ro_read asegs m ((mt_baseA X from + Z.of_nat j) / 8 + SHB) [b] 0 b (wz (Z.shiftr (mt_baseA X from + Z.of_nat j) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 Hr1 Hr2.
  zhide. unfold PC_MT_L.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.

  assert (RDS : ov_read_bytes asegs m (wa (mt_baseA X from + Z.of_nat j)) 1 = Some [Z_to_bv 8 v]).
  { destruct from as [i|i]; cbn [mt_baseA Zg_infl_a_match.from_ok] in FOK |- *.
    - destruct FW as [NWB LW]. pose proof GW as GWc. unfold iwin in GWc.
      destruct (is_window_blk s1) as [wb|]; [| exfalso; exact (NWB eq_refl)]. cbn [Z_irep.win_addr] in GWc.
      pose proof (RefInflateA_MATCH1.mc_read win ob put0 (FWin i) j ltac:(lia) ltac:(lia) I) as MR. rewrite RefInflateA_MATCH1.from_add_Win in MR. fold v in MR.
      rewrite <- MR. replace (il_Aw (ix_L X) + i + Z.of_nat j) with (il_Aw (ix_L X) + (i + Z.of_nat j)) by lia.
      exact (u8arr_read asegs _ _ _ (i + Z.of_nat j) _ _ GWc (av8_nth win (iwsz s1) (i + Z.of_nat j) ltac:(lia)) ltac:(lia) eq_refl).
    - pose proof (RefInflateA_MATCH1.mc_read win ob put0 (FOut i) j ltac:(lia) ltac:(lia) ltac:(cbn; lia)) as MR. rewrite RefInflateA_MATCH1.from_add_Out in MR. fold obj in MR. fold v in MR.
      rewrite <- MR. replace (il_NO (ix_L X) + i + Z.of_nat j) with (il_NO (ix_L X) + (i + Z.of_nat j)) by lia.
      exact (u8arr_read asegs _ _ _ (i + Z.of_nat j) _ _ OUT (Z_infl_defs2.iout_bytes_nth (ix_rest0 X) (icset_outbuf c obj) (put0 + Z.of_nat j) (i + Z.of_nat j) ltac:(lia)) ltac:(lia) eq_refl). }

  destruct (ix_out_home RT AF X Σ m XO HS HA CPA) as (q & l & Hq1 & Hq2 & _ & ACC & _ & _ & INq).   (* n = 0: chunk or frame slot *)
  destruct (ACC (il_NO (ix_L X) + (put0 + Z.of_nat j) - q) ltac:(lia)) as (b2 & BY2 & SHOK2). clear ACC.
  replace (q + (il_NO (ix_L X) + (put0 + Z.of_nat j) - q)) with (il_NO (ix_L X) + (put0 + Z.of_nat j)) in BY2, SHOK2 by lia.
  assert (BB2 : bv_unsigned b2 < 8) by (destruct SHOK2 as [H|H]; lia).
  unfold shad in BY2.
  pose proof (u8ro_read asegs m ((il_NO (ix_L X) + (put0 + Z.of_nat j)) / 8 + SHB) [b2] 0 b2 (wz (Z.shiftr (il_NO (ix_L X) + (put0 + Z.of_nat j)) 3 + SHB)) BY2 eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD2.
  clear Hq1 Hq2 INq BY2.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y5 y6 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 y5 y6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_MT_P) fc rv mm ro)) end).
  { intros y5 y6. unfold PC_MT_P.
    zs. zs. zs. rewrite (sxb_small b2) by lia. clear RD2.
    zs. cbv beta. rewrite (bv8_small v) by exact RV. clear RDS.
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
        assert (REST2 : forall y6 y7 : word,
          evt sg Q (MS (mkR x1 x2 x3 x4 x5 y6 y7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_MATCH_C) fc rv mm ro)) end).   (* [A14]          1.4's temps are t1 / t2 (       ,        ) *)
    { intros z6 z7. unfold PC_MATCH_C.
      zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. pose proof (proj2 (ix_zsh_apart RT AF X Σ m XO HS HA)) as ZSHNO.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS.
      pose proof (u8arr_store_ok asegs _ _ _ (put0 + Z.of_nat j) (wa (il_NO (ix_L X) + (put0 + Z.of_nat j))) OUT ltac:(lia) eq_refl) as SOK.
      zs. rewrite le1_wz_byte by exact RV.
      pose proof (u8arr_write asegs _ _ _ (put0 + Z.of_nat j) (Z_to_bv 8 v) OUT ltac:(lia)) as OUT2. clear OUT.
      store_done.
      clear SEPNO ZSHNO.
      rewrite Z_infl_defs.iout_bytes_store in OUT2 by (cbn [ic_outbuf icset_outbuf]; lia). cbn [ic_outbuf icset_outbuf] in OUT2.
      replace (put0 + Z.of_nat j + 1) with (put0 + Z.of_nat (S j)) in OUT2 by lia.
      pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (arr_set obj (put0 + Z.of_nat j) v)) (put0 + Z.of_nat (S j)) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB2.
      apply (f_equal Z.of_nat) in LOB2.
      zs. zs. zs. zs. zs. br_cases K.
      -
        eapply (IH X s1 c r from n (S j) Σ);
          [ unfold Zg_infl_a_match.mtw; cbn [RefInflateA_MATCH1.mc_obn]; fold win ob put0; fold obj; fold v;
            eapply ILOOPp_intro; try reflexivity; [| exact (AM _ MU WM)]
          | unfold MTL; hred; rewrite Nat2Z.inj_succ; repeat split; ireg
          | exact XO | exact HS | exact Pwin | exact Rp | exact Rpn | exact Pout | exact Rn31 | exact LIN0 | exact RNX | exact FOK | exact FW | exact TOB | lia | lia | exact HWBX ].   (* [N4a] *)
        ired. ma_close_imemp RT AF m c.
      -
        assert (EJ : Z.to_nat n = S j) by lia.
        zs. apply evt_done. eexists. rewrite EJ. split.
        + unfold Zg_infl_a_match.mtw; cbn [RefInflateA_MATCH1.mc_obn]; fold win ob put0; fold obj; fold v.
          eapply ILOOPp_intro; try reflexivity; [| exact (AM _ MU WM)].
          ired. ma_close_imemp RT AF m c.
        + unfold MTX; hred. repeat split; ireg. }
    zs. destruct SHOK2 as [G0 | (G1 & G2)].
    + rewrite G0. if_false. apply REST2.
    + ifT. zs. zs.
      replace (Z.land (il_NO (ix_L X) + (put0 + Z.of_nat j)) 7) with ((il_NO (ix_L X) + (put0 + Z.of_nat j)) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
      ifT_s. apply REST2. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (mt_baseA X from + Z.of_nat j) 7) with ((mt_baseA X from + Z.of_nat j) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Definition MTT (X : ictx) (r : iregs) (from : fromptr) (n : Z) (q : iscrh) : Prop :=
  h13 q = wz n /\ h14 q = wz (mt_baseA X from) /\ h17 q = wz (il_NO (ix_L X) + ir_put r)
  /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108) /\ h28 q = wz (il_As (ix_L X) + 28) /\ h7 q = wz (il_As (ix_L X) + 56)
  /\ h19 q = wz (ir_bits r) /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h29 q = wz (ir_left r)
  /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h1 q = wz (il_As (ix_L X) + 8).

Lemma mtG_tail : forall X s c r from n Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_MATCH_T q ms -> MTT X r from n q ->
  ix_ok X -> IΣ RT X Σ -> (is_window_blk s <> None -> ix_hasw X = true) ->
  0 <= ir_put r -> 0 < n -> n <= ir_left r -> n <= is_length s -> is_length s < 2^32 ->
  ir_put r + ir_left r = arr_len (ic_outbuf c) -> arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) -> arr_len (ic_outbuf c) < 2^31 ->
  0 <= arr_len (ix_input X) -> 0 <= ir_next r ->
  from_ok (is_window s) (ic_outbuf c) (ir_put r) n from ->
  match from with FWin _ => is_window_blk s <> None /\ arr_len (is_window s) = (iwsz s) | FOut _ => True end ->
  (forall t, 0 <= t < ir_put r -> 0 <= arr_get (ic_outbuf c) t < 256) -> 0 <= is_mode s < 2^31 ->
  is_wbits s = ix_wb X ->   (* [N4a] *)
  evt asegs (IPOST RT X Σ (Zg_infl_a_match.mt_res s c r from n)) ms.
Proof.
  intros X s c r from n Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms
         HL HQ XO HS Pwin Rp Hn0 Hnl HnL RLEN Rpl Pout Pout1 LIN0 RNX FOK FW TOB RMODE HWBX.
  destruct HL as (m & -> & HMEM & HA). unfold MTT in HQ. hred_in HQ.
  destruct HQ as (E13 & E14 & E17 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29 & E26 & E1).
  subst x13 x14 x17 x10 x30 x31 x28 x7 x19 x27 x20 x29 x26 x1. hred.
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (bv_swrap32_range (is_length s)) as RSL. pose proof (sx32_wz_u (is_length s)) as ESL.
  zhide. unfold PC_MATCH_T.

  zs. zs. zs. zs. if_false. zs. rewrite ESL.
  zs. rewrite bv_swrap32_sub_land. set (l1 := bv_swrap 32 (is_length s - n)). pose proof (bv_swrap32_range (is_length s - n)) as Rl1. fold l1 in Rl1.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XSEP.
  zs. zs. zs.
  set (s1 := iset_length s (is_length s - n)).

  eapply evt_cut.
  { eapply (mtG_loop (Z.to_nat n) X s1 c r from n 0 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ unfold Zg_infl_a_match.mtw; cbn [RefInflateA_MATCH1.mc_obn Z.of_nat]; eapply ILOOPp_intro; try reflexivity; [| exact (AM _ MU WM)]
      | unfold MTL; hred; cbn [Z.of_nat]; rewrite !Z.add_0_r; repeat split; try reflexivity; ireg
      | exact XO | exact HS | exact Pwin | exact Rp | lia | exact Pout | lia | exact LIN0 | exact RNX | exact FOK | exact FW | exact TOB | lia | lia | exact HWBX ].   (* [N4a] *)
    subst s1. unfold iset_length. ired. rewrite ?Z.add_0_r. ma_close_imemp RT AF m c. }
  clear FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM AM HA LOB XOS p1 p2 dt p3 resv j0 j112 j512 j520.
  intros ms1 ([y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y24 y26 y27 y28 y29 y30 y31 F1 fc1] & HL1 & HX1).
  destruct HL1 as (m1 & -> & HMEM & HA). unfold MTX in HX1. hred_in HX1.
  destruct HX1 as (E6 & E13 & E15 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29 & E26 & E1).
  subst y6 y13 y15 y27 y10 y28 y29 y31 y19 y26 y30 y21 y1. hred.   (* [A14]          y22 (MTX's old h7) dropped with E7 *)
  unfold Zg_infl_a_match.mtw in HMEM. rewrite Z2Nat.id in HMEM by lia.
  change (icset_outbuf c (mc_obn (is_window s1) (ic_outbuf c) (ir_put r) from (Z.to_nat n))) with (mt_c s c r from n) in HMEM.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fret & Fnext) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fret, Fnext in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ired_in FRM. ired_in OUT. ired_in ZS. ired_in ST.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (mt_c s c r from n) (ir_put r + n) ltac:(lia)) as LOB.
  apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m1) as MU. pose proof (wmono_refl asegs m1) as WM.
  assert (AM : forall m', munch (ix_WfS X) m1 m' -> wmono asegs m1 m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m1 m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. subst s1. ired_in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS. ired_in ZS.
  lazymatch type of GW with iwin _ _ _ ?sx => assert (PwinL : is_window_blk sx <> None -> ix_hasw X = true) by exact Pwin end.
  lazymatch type of GW with iwin _ _ _ ?sx => assert (PwbL : is_window_blk sx <> None -> is_wbits sx = ix_wb X) by (intros _; exact HWBX) end.   (* [N4a] *)
  unfold PC_MT_X. unfold Zg_infl_a_match.mt_res. cbv zeta.

  zs. zs. zs. if_false. zs. rewrite (sx32_wz_u (is_length s - n)). fold l1. zs. zs. zs. br_cases K.
  -
    apply (proj1 (land64_zero_iff l1 ltac:(lia))) in K. unfold l1 in K. apply (proj1 (bv_swrap32_zero_iff (is_length s - n) ltac:(lia))) in K.
    replace (is_length s - n =? 0) with true by (symmetry; apply Z.eqb_eq; exact K).
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
    apply evt_done. cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode, iset_length. ired. ma_close_imem RT AF m1 c.
  - assert (K' : is_length s - n <> 0).
    { intros E. apply K. apply (proj2 (land64_zero_iff l1 ltac:(lia))). unfold l1. apply (proj2 (bv_swrap32_zero_iff (is_length s - n) ltac:(lia))). exact E. }
    replace (is_length s - n =? 0) with false by (symmetry; apply Z.eqb_neq; exact K').
    zs. apply evt_done. cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_length. ired. ma_close_imem RT AF m1 c.
Qed.

Lemma mtG_after : forall X s c r from n Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_MATCH_T q ms -> MTT X r from n q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> is_mode s = MATCH -> ir_out r = arr_len (ic_outbuf c) ->
  0 <= ir_put r -> 0 < n <= ir_left r -> n <= is_length s -> is_length s < 2^32 -> ir_put r + ir_left r = arr_len (ic_outbuf c) -> 0 <= ir_next r ->
  from_ok (is_window s) (ic_outbuf c) (ir_put r) n from ->
  match from with FWin _ => is_window_blk s <> None /\ arr_len (is_window s) = (iwsz s) | FOut _ => True end ->
  evt asegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r from n) ms' /\ PATG X (wof (Zg_infl_a_match.mt_res s c r from n))) ms.
Proof.
  intros X s c r from n Σ q ms HL HQ XO HS HP HM HOUT Rp Hn HnL RLEN Rpl RNX FOK FW.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold MATCH; lia).
  pose proof (xo_ni _ XO) as (_ & LIN0 & _).
  eapply evt_mono.
  { exact (mtG_tail X s c r from n Σ q ms HL HQ XO HS Pwin Rp ltac:(lia) ltac:(lia) HnL RLEN Rpl Pout ltac:(rewrite Pout; exact Pout1) ltac:(lia) RNX FOK FW POB RMODE Pwb). }   (* [N4a] *)
  cbv beta. intros ms' H'. split; [exact H'|].
  unfold Zg_infl_a_match.mt_res. destruct (is_length s - n =? 0); cbn [wof];
    (eapply Zg_infl_a_match.PATG_mt; [exact HP| exact HM| exact HOUT| reflexivity ..| | exact Rp| exact Hn| exact Rpl| exact FOK]); [right; reflexivity| left; exact HM].
Qed.

Definition PC_MATCH_B : Z := 0xa29dc.

Definition MTB (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  h11 q = wz (is_offset s) /\ h13 q = wz (bv_swrap 32 (is_offset s)) /\ h12 q = wz (ir_put r) /\ h17 q = wz (il_NO (ix_L X) + ir_put r)
  /\ h15 q = wz (il_As (ix_L X) + 7160) /\ h16 q = wz (il_As (ix_L X) + 76)
  /\ h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108) /\ h28 q = wz (il_As (ix_L X) + 28) /\ h7 q = wz (il_As (ix_L X) + 56)
  /\ h19 q = wz (ir_bits r) /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h29 q = wz (ir_left r)
  /\ h26 q = wz (il_NI (ix_L X) + ir_next r).

Lemma matchG_pre : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_MATCH q ms -> hhome X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  1 <= is_offset s < 2^32 -> 0 <= ir_left r -> 0 <= ir_put r < 2^31 -> ir_out r - ir_left r = ir_put r -> ir_out r < 2^32 -> 0 <= ir_next r ->
  ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => if ir_left r =? 0 then ILEAVE RT X (mkW s c r) Σ ms'
                        else exists q', ILOOPh RT X (mkW s c r) Σ PC_MATCH_B q' ms' /\ MTB X s r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HP ROFF Rl Rp EOL ROUT RNX RPUT.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_MATCH.
  zs. br_cases K.
  2:{
      replace (ir_left r =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      zs. zs. zs. zs. zs. if_true.
      apply evt_done. eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMK; [exact HMEM| reflexivity..]| exact HA]. }
  replace (ir_left r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  clear HMEM.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.

  zs. zs. zs. zs. zs. if_false.
  zs. zs. zs. zs. zs. zs. zs. zs.
  apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold MTB; hred. rewrite EOL, Z.add_0_r. repeat split; try reflexivity; ireg. }
  ma_close_imem RT AF m c.
Qed.

Local Ltac fin_T HMEM HA :=
  apply evt_done; eexists; split; [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]|];
  unfold MTT; hred; cbn [mt_baseA]; repeat split; try reflexivity; ireg.

Lemma matchG_core : match_coreG RT.
Proof.
  intros X [s c r] Σ q ms HL HH E26 XO HS HW HT HP HM. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & Hlen1 & Hoff).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  assert (Pwb' : is_wbits s = ix_wb X) by exact Pwb. pose proof (xo_wb _ XO) as XWB0.   (* [N4a] *)
  destruct (match_win_facts s HCORE ltac:(lia)) as (Hws & Hwh & Hwn & _). pose proof (iwsz_range s ltac:(lia)) as HWR.
  assert (HWIN : 1 <= is_whave s -> is_wsize s = (iwsz s) /\ is_window_blk s <> None /\ arr_len (is_window s) = (iwsz s)).
  { intros H1. destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _).
    assert (NE : is_wsize s <> 0) by (intros E; destruct (C6 E); lia).
    pose proof (C3 NE) as EWS. rewrite (shl32_1_pow (is_wbits s)) in EWS by lia. change (2 ^ is_wbits s) with (iwsz s) in EWS.   (* [N4a] *)
    split; [exact EWS|]. split; [intros EN; exact (NE (C1 EN))|].
    destruct (C2 ltac:(intros EN; exact (NE (C1 EN)))) as [LW _]. rewrite (shl32_1_pow (is_wbits s)) in LW by lia. exact LW. }   (* [N4a] *)
  assert (Csane : is_sane s = 1) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&H&_); exact H).
  assert (Clen : 0 <= is_length s < 2^32) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&_&H); exact H).
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold MATCH; lia).
  assert (HAV : ir_left r < 2^31 /\ ir_put r < 2^31) by (rewrite Pout in Rpl; lia).
  assert (EOL : ir_out r - ir_left r = ir_put r) by lia.
  pose proof (xo_ni _ XO) as (_ & LIN0 & _).
  apply (id : _ -> hide _) in HWIN.
  rewrite (RefInflateA_MATCH1.arm_MATCH_eq s c r Csane).
  eapply evt_cut; [exact (matchG_pre X s c r Σ q ms HL HH E26 XO HS HP ltac:(lia) ltac:(lia) ltac:(lia) EOL ltac:(lia) ltac:(lia) ltac:(lia))|].
  intros ms0 H0.
  destruct (ir_left r =? 0) eqn:KL.
  {   apply evt_done. split; [exact H0| exact HP]. }
  apply Z.eqb_neq in KL.
  destruct H0 as ([x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] & HL0 & HQ0).
  destruct HL0 as (m & -> & HMEM & HA). unfold MTB in HQ0. hred_in HQ0.
  destruct HQ0 as (E11 & E13 & E12 & E17 & E15 & E16 & E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29 & E26').
  subst x11 x13 x12 x17 x15 x16 x1 x10 x30 x31 x28 x7 x19 x27 x20 x29 x26. hred.   (* [A14]          1.4 loads a5 / a6 = st + 7160 / st + 76 (        /        ) and leaves t0 / t1 *)
  clear RH HCORE HWB Pfl Pgz PNP PHW Rin.
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (bv_swrap32_range (is_length s)) as RSL. pose proof (sx32_wz_u (is_length s)) as ESL. set (sl := bv_swrap 32 (is_length s)) in *.
  unfold RefInflateA_MATCH1.mt_plan. rewrite EOL. rewrite (wrap32_id (ir_put r)) by lia.
  zhide. unfold PC_MATCH_B.
  zs. br_cases K2.
  -
    apply (proj1 (sx32u_le_small (is_offset s) (ir_put r) ltac:(lia) ltac:(lia))) in K2.
    replace (ir_put r <? is_offset s) with false by (symmetry; apply Z.ltb_ge; lia). cbv beta iota zeta.
    set (n := RefInflateA_MATCH1.mt_clamp r (is_length s)) in *.
    assert (RN : 0 < n <= ir_left r /\ n <= is_length s) by (subst n; unfold RefInflateA_MATCH1.mt_clamp; destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
    rewrite (RefInflateA_MATCH1.match_copy_eq (is_window s) (ic_outbuf c) (ir_put r) (FOut (ir_put r - is_offset s)) n) by (cbn; lia). cbv beta iota zeta.
    rewrite !wrap32_id by lia.
    eapply (evt_mono asegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r (FOut (ir_put r - is_offset s)) n) ms' /\ PATG X (wof (Zg_infl_a_match.mt_res s c r (FOut (ir_put r - is_offset s)) n))));
      [| intros ms' H'; exact H'].
    eapply (evt_cut asegs (fun ms1 => exists q', ILOOPh RT X (mkW s c r) Σ PC_MATCH_T q' ms1 /\ MTT X r (FOut (ir_put r - is_offset s)) n q')).
    2:{ intros ms1 (q' & HJ & HQ').
        exact (mtG_after X s c r _ n Σ q' ms1 HJ HQ' XO HS HP HM HWF Rp (proj1 RN) (proj2 RN) (proj2 Clen) Rpl ltac:(lia) ltac:(cbn; lia) I). }

    zs. zs. zs. zs. if_false. zs. rewrite ESL. fold sl. zs. zs.
    zs. br_cases K5.
    + apply (proj1 (Zg_infl_a_match.sx32u_lt_small' (is_length s) (ir_left r) ltac:(lia) ltac:(lia))) in K5.
      assert (En : n = is_length s) by (subst n; unfold RefInflateA_MATCH1.mt_clamp; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity).
      assert (Esl : sl = is_length s) by (subst sl; apply bv_swrap32_id; lia).
      rewrite En. rewrite Esl. fin_T HMEM HA.
    + assert (K5' : ir_left r <= is_length s).
      { destruct (Z.le_gt_cases (ir_left r) (is_length s)) as [H|H]; [exact H|]. exfalso.
        apply (proj2 (Zg_infl_a_match.sx32u_lt_small' (is_length s) (ir_left r) ltac:(lia) ltac:(lia))) in H. fold sl in H. lia. }
      assert (En : n = ir_left r) by (subst n; unfold RefInflateA_MATCH1.mt_clamp; destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
      zs. rewrite En. fin_T HMEM HA.
  -
    assert (K2' : ir_put r < is_offset s).
    { destruct (Z.le_gt_cases (is_offset s) (ir_put r)) as [H|H]; [| exact H]. exfalso.
      apply (proj2 (sx32u_le_small (is_offset s) (ir_put r) ltac:(lia) ltac:(lia))) in H. lia. }
    replace (ir_put r <? is_offset s) with true by (symmetry; apply Z.ltb_lt; lia).
    set (cw := is_offset s - ir_put r) in *.
    rewrite (wrap32_id cw) by lia.

    zs. zs. zs. zs. if_false. zs. zs. fold cw.
    zs. br_cases K3.
    2:{
        assert (Kf : is_whave s < cw).
        { destruct (Z.le_gt_cases cw (is_whave s)) as [H|H]; [| exact H]. exfalso.
          apply (proj2 (sx32u_le_small cw (is_whave s) ltac:(lia) ltac:(lia))) in H. lia. }
        replace (is_whave s <? cw) with true by (symmetry; apply Z.ltb_lt; exact Kf). cbv beta iota.
        zs. zs. zs. zs. if_false.
        zs. rewrite Csane. zs. br_false.
        zs. zs. zs. zs. zs. if_true.
        zs. zs. pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
        zs. zs. if_true.
        zs. pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
        unfold hide in Pwin.
        apply evt_done. split.
        - cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; [| exact (AM _ MU WM)].
          clear HMEM. ma_close_imem RT AF m c.
        - cbn [wof]. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr. }

    assert (Kok : cw <= is_whave s) by (apply (proj1 (sx32u_le_small cw (is_whave s) ltac:(lia) ltac:(lia))); exact K3).
    replace (is_whave s <? cw) with false by (symmetry; apply Z.ltb_ge; exact Kok).
    rewrite (bv_swrap32_id cw) by lia.
    unfold hide in HWIN. destruct (HWIN ltac:(lia)) as (EWS & NWB & LW).
    assert (HASW : ix_hasw X = true) by (apply Pwin; exact NWB).
    assert (FWo : match FWin 0 with FWin _ => is_window_blk s <> None /\ arr_len (is_window s) = (iwsz s) | FOut _ => True end) by (split; assumption).   (* [N4a] *)
    assert (EWA : win_addr (ix_L X) (is_window_blk s) = il_Aw (ix_L X)) by (destruct (is_window_blk s); [reflexivity| contradiction]).
    rewrite EWA in GA. pose proof (ix_win_live RT X Σ XO HS HASW) as INW.

    zs. zs. zs. zs. zs. if_false. zs.

    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt ?sg _ (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
        assert (REST2 : forall (cwx idx : Z) (y12 y15 : word), 0 < cwx <= 32768 -> 0 <= idx -> idx + Z.min (is_length s) cwx <= 32768 ->
          evt sg (fun ms1 => exists q', ILOOPh RT X (mkW s c r) Σ PC_MATCH_T q' ms1 /\ MTT X r (FWin idx) (RefInflateA_MATCH1.mt_clamp r (Zg_infl_a_match.lminw s cwx)) q')
            (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz idx) y12 (wz cwx) x14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0xa2ab0) fc rv mm ro)) end).
    { intros cwx idx y12 y15 Rcw Ridx Ridx2.

      zs. zs. zs. zs. zs. if_true.
      zs. zs. zs. zs. zs. if_false. zs. rewrite ESL. fold sl.

      with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
        lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
          assert (REST1 : evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (wz (Zg_infl_a_match.lminw s cwx)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0xa2ae8) fc rv mm ro)) end).
      { assert (RLM : 0 < Zg_infl_a_match.lminw s cwx <= cwx /\ Zg_infl_a_match.lminw s cwx <= is_length s)
          by (unfold Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) cwx); lia).
        set (v := Zg_infl_a_match.lminw s cwx) in *.
        zs. zs. rewrite (Zg_infl_defs.zx32_small idx) by lia. zs. zs. br_cases K6.
        + replace (RefInflateA_MATCH1.mt_clamp r v) with v by (unfold RefInflateA_MATCH1.mt_clamp; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity). fin_T HMEM HA.
        + zs. replace (RefInflateA_MATCH1.mt_clamp r v) with (ir_left r) by (unfold RefInflateA_MATCH1.mt_clamp; destruct (Z.ltb_spec (ir_left r) v); lia). fin_T HMEM HA. }
      zs. br_cases K5.
      *
        apply (proj1 (sx32u_lt_small (is_length s) cwx ltac:(lia) ltac:(lia))) in K5.
        replace (Zg_infl_a_match.lminw s cwx) with cwx in * by (unfold Zg_infl_a_match.lminw; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity). exact REST1.
      * assert (K5' : is_length s <= cwx).
        { destruct (Z.le_gt_cases (is_length s) cwx) as [H|H]; [exact H|]. exfalso.
          apply (proj2 (sx32u_lt_small (is_length s) cwx ltac:(lia) ltac:(lia))) in H. fold sl in H. lia. }
        assert (Esl : sl = is_length s) by (subst sl; apply bv_swrap32_id; lia).
        replace (Zg_infl_a_match.lminw s cwx) with (is_length s) in * by (unfold Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) cwx); lia).
        zs. rewrite Esl at 1. exact REST1. }
    zs. br_cases K4.
    +
      replace (is_wnext s <? cw) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd].
      change (if is_length s <? cw then is_length s else cw) with (Zg_infl_a_match.lminw s cw).
      set (n := RefInflateA_MATCH1.mt_clamp r (Zg_infl_a_match.lminw s cw)) in *.
      assert (RN : 0 < n <= ir_left r /\ n <= is_length s /\ n <= cw)
        by (subst n; unfold RefInflateA_MATCH1.mt_clamp, Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) cw); [destruct (Z.ltb_spec (ir_left r) (is_length s))| destruct (Z.ltb_spec (ir_left r) cw)]; lia).
      rewrite (RefInflateA_MATCH1.match_copy_eq (is_window s) (ic_outbuf c) (ir_put r) (FWin (is_wnext s - cw)) n) by (cbn; lia). cbv beta iota zeta.
      rewrite !wrap32_id by lia.
      eapply (evt_mono asegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r (FWin (is_wnext s - cw)) n) ms' /\ PATG X (wof (Zg_infl_a_match.mt_res s c r (FWin (is_wnext s - cw)) n))));
        [| intros ms' H'; exact H'].
      eapply evt_cut.
      { zs. apply (REST2 cw (is_wnext s - cw)); [lia| lia| lia]. }
      intros ms1 (q' & HJ & HQ'). fold n in HQ'.
      exact (mtG_after X s c r _ n Σ q' ms1 HJ HQ' XO HS HP HM HWF Rp (proj1 RN) (proj1 (proj2 RN)) (proj2 Clen) Rpl ltac:(lia)
               ltac:(cbn; split; [lia| split; [rewrite LW; lia| exact POW]]) FWo).
    +
      replace (is_wnext s <? cw) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
      rewrite (wrap32_id (cw - is_wnext s)) by lia.
      change (if is_length s <? cw - is_wnext s then is_length s else cw - is_wnext s) with (Zg_infl_a_match.lminw s (cw - is_wnext s)).
      set (n := RefInflateA_MATCH1.mt_clamp r (Zg_infl_a_match.lminw s (cw - is_wnext s))) in *.
      assert (RN : 0 < n <= ir_left r /\ n <= is_length s /\ n <= cw - is_wnext s)
        by (subst n; unfold RefInflateA_MATCH1.mt_clamp, Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) (cw - is_wnext s)); [destruct (Z.ltb_spec (ir_left r) (is_length s))| destruct (Z.ltb_spec (ir_left r) (cw - is_wnext s))]; lia).
      rewrite (RefInflateA_MATCH1.match_copy_eq (is_window s) (ic_outbuf c) (ir_put r) (FWin (is_wsize s - (cw - is_wnext s))) n) by (cbn; lia). cbv beta iota zeta.
      rewrite !wrap32_id by lia.
      eapply (evt_mono asegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r (FWin (is_wsize s - (cw - is_wnext s))) n) ms'
                                       /\ PATG X (wof (Zg_infl_a_match.mt_res s c r (FWin (is_wsize s - (cw - is_wnext s))) n))));
        [| intros ms' H'; exact H'].
      eapply evt_cut.
      {
        zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs.
        apply (REST2 (cw - is_wnext s) (is_wsize s - (cw - is_wnext s))); [lia| lia| lia]. }
      intros ms1 (q' & HJ & HQ'). fold n in HQ'.
      exact (mtG_after X s c r _ n Σ q' ms1 HJ HQ' XO HS HP HM HWF Rp (proj1 RN) (proj1 (proj2 RN)) (proj2 Clen) Rpl ltac:(lia)
               ltac:(cbn; split; [lia| split; [rewrite LW; lia| exact POW]]) FWo).
Qed.

Lemma arm_MATCH_okG : forall flush, arm_stmtg RT flush MATCH PC_MATCH (arm_MATCH ivar_ref).
Proof.
  intros flush X w Σ x11 x12 ms _ HL XO HS HW HT HP HM.
  destruct (ILOOPk_of_ILOOP RT X w Σ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & E26 & HH).
  exact (matchG_core X w Σ q ms HK HH E26 XO HS HW HT HP HM).
Qed.
End A_MATCHG.
