(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_a_len1A.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_a_len1A.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_a_len1A.v, source md5
  , moved md5                                  *)
(* reloc-p4cfb 77fcc5671de52e1b915630e285df5e9a *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_c_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_MATCH1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENEXT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_len1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.BI.Zg_infl_c_kit2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.B.R_cache_defs_x.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Notation bsegs := RtImageB.rtb_psegs.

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
Import Z_infl_c_pure Z_infl_c_tab.
Local Notation pullr := RefInflateArmLib.pullr.
Import Zg_infl_c_kit.

Local Ltac gc_at Gc MU :=
  lazymatch type of MU with munch ?W ?ma ?mb =>
    let H := fresh "Gc1" in
    pose proof Gc as H; apply (icodes_munch bsegs ma mb _ _ W) in H; [| exact MU| cbn [disjoint_from]; slia] end.

Definition PC_LEN_S : Z := 0xa44c8.
Definition PC_LEN_L1g : Z := 0xa45d4.
Definition PC_LEN_L2g : Z := 0xa474c.

Section A_LENG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition DECGqv (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (rb : iregs) (RES : ares Z) (rf : iregs) (p : codeptr) (index need : Z -> Z)
    (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ rf = r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ REGS c r1 /\ pulled rb r1
                  /\ ILOOPV RT X (mkW s c rb) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ pulled rb r1 /\ ILEAVE RT X (mkW s c r1) Σ ms').
Definition DECGhv (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (rb : iregs) (RES : ares Z) (rf : iregs) (p : codeptr) (index need : Z -> Z)
    (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ rf = r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ REGS c r1 /\ pulled rb r1
                  /\ ILOOPV RT X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ pulled rb r1 /\ ILEAVE RT X (mkW s c r1) Σ ms').

Lemma lenG_pre : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LEN q ms -> hhome X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 0 <= is_lenbits s < 2^32 -> (ir_have r < 6 \/ ir_left r < 258 \/ 8 <= ir_bits r) ->
  evt bsegs (fun ms' => exists q', ILOOPV RT X (mkW (iset_back s 0) c r) Σ PC_LEN_D q' ms' /\ LD X (iset_back s 0) r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HREGS HP RLB HSLOW.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
  assert (HAV : ir_have r < 2^31 /\ ir_left r < 2^31) by (rewrite Pin in Rnh; rewrite Pout in Rpl; lia). clear RH Rin.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN.

  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y10 y11 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LEN_S) fc rv mm ro)) end).
  (* [B14        ] 1.4: have < 6 (       ), left < 258 (       ), then 7 < bits (        li 7;         bltu) *)
  2:{ zs. zs. br_cases KG; [apply REST|]. zs. zs. zs. br_cases KL; [apply REST|]. zs. zs. br_true. apply REST. }
  intros y10 y11. unfold PC_LEN_S.

  (* [B14         a5p5] 1.4 hoists `ld a0,200(s1)` (       , NEW in               ) above the first shadow test, so
     6 steps before it and 4 after the `sw zero` (1.3.1: 5 and 5) *)
  zs. zs. zs. zs. zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.

  zs. zs. zs. zs. if_true.
  zs.
  zs. zs. zs. zs. zs. zs. zs. zs. if_true. zs. zs.
  unfold hide in Pwin.
  apply evt_done. eexists. split; [eapply (ILOOPV_intro RT); try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold LD. hred. ired. repeat split; try reflexivity; ireg. }
  unfold iset_back. ired. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB Pin Pin1 Pwin PwbP Pout Pout1 HAV RB Rn Rh Rnh; ma_close_imemv RT AF m c).
Qed.

Definition len_L1 (X : ictx) (s : inflate_state) (r0 r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h17 q = wz 1 /\ h19 q = wz (Z.ones (is_lenbits s))
  /\ h20 q = wz (Z.shiftl (ir_have r0) 32) /\ h14 q = wz (ir_have r0) /\ h22 q = wz (ir_bits r0)
  /\ h6 q = wz (ir_have r) /\ h31 q = wz (ir_have r) /\ h7 q = wz (8 * ir_have r)
  /\ h28 q = wz (il_NI (ix_L X) + ir_next r) /\ h11 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h15 q = wz (ir_bits r) /\ h5 q = wz (ir_bits r) /\ h23 q = wz (ir_hold r).

Lemma lenG_loop1 : forall k X s c r0 r rf Σ q ms,
  ILOOPV RT X (mkW s c r0) Σ PC_LEN_L1g q ms -> len_L1 X s r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 -> PATG X (mkW s c r) ->
  0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  ir_bits r < code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r))) ->
  dchk k c (dec_idx1 (is_lenbits s)) code_bits (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r = Some rf ->
  evt bsegs (DECGqv X Σ s c r0 (DECODE_k k (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits (mkW s c r)) rf
               (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits PC_LEN_J1 (len_Q1 X s r0)) ms.
Proof.
  induction k as [|k IH]; intros X s c r0 r rf Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS HPL0 HAV0 HB0 HP RN CPO HB HD.
  { exfalso. exact (CK_short0 _ _ _ _ _ _ _ HD HB). }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pwin.
  apply (id : _ -> hide _) in Pwin.
  destruct HL as (m & -> & HMEM & HA). unfold len_L1 in HQ. hred_in HQ.
  destruct HQ as (E1 & E15 & E16 & E31 & E19 & E20 & E26 & E5 & E30 & E6 & E7 & E11 & E14 & E17 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. frame_pin328 FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *.
  pose proof (ones_range15 n RN) as RMK.
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI0 RN0].
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p 0 CPO ltac:(lia) ltac:(lia)) as CPR0.
  zhide. unfold PC_LEN_L1g.
  zstep. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (DC_dry k p (dec_idx1 n) code_bits s c r) by lia.
      pose proof (CK_dry _ _ _ _ _ _ _ _ HD HB H0) as ->.
      zs. zs. zs. zs. zs.
      zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      rewrite ?(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_c_tabA.shl32_shr32
        (ir_have r0)) in FRM by lia. rewrite
        ?(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_c_tabA.shl32_shr32 (ir_have
        r0)) by lia.
      rewrite ?(R_cache_defs_x.shl32_shr32 (ir_have r0)) in FRM by lia. rewrite ?(R_cache_defs_x.shl32_shr32 (ir_have r0)) by lia.
      rewrite ?(stub_zx32 (ir_have r0)) in FRM by lia. rewrite ?(stub_zx32 (ir_have r0)) by lia.
      rewrite ?(stub_shl3 (ir_have r0)) in FRM. rewrite ?(stub_shl3 (ir_have r0)).
      unfold hide in Pwin. unfold hide in RH.
      apply evt_done. right. exists r. split; [reflexivity|]. split; [exact HPL0|].
      rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
      replace (il_NI (ix_L X) + ir_next r0 + ir_have r0) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
      frame_recast328 FRM.
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 Rp Rpl Rl HAV RB RH RBy Rn Rh Rnh CPO RN p n H0 PC1 PC2 PC3 PC4 PC5 HAV0 HB0; ma_close_imeml RT AF m c).
      all: ireg. }

  pose proof (CK_pull _ _ _ _ _ _ _ _ HD HB ltac:(lia)) as HD'.
  rewrite (DC_pull k p (dec_idx1 n) code_bits s c r) by lia.
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r0 r HREGS HB0 HPL0 ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5' & E6' & E3 & E4 & E7' & E8 & E9 & RH1).
  pose proof (hold64_of_pull _ _ RH1 ltac:(lia)) as RH1'.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in RH1.
  zs. zs. zs. br_true. zs. zs. br_true.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  (* [B14         a5p10] b13's three steps (srli, add, lb); a21's fourth zs is ASan-only. 1.4 B's L1 body is 1:1 with
     1.3.1's here (       ..       ), so the `bne` is stepped after the REST block, as in 1.3.1 *)
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y10 y12 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LEN_P1) fc rv mm ro)) end).
  { intros y10 y12. unfold PC_LEN_P1. unfold iin in IN.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. fold (iin m X) in IN. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    unfold hide in RH1.
    replace (arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r + ir_hold r) with (ir_hold (pullr c r)) by lia.
    pose proof (dec_idx1_land n (ir_hold (pullr c r)) ltac:(lia) RN) as EI1. pose proof (dec_idx1_range n (ir_hold (pullr c r)) ltac:(lia) RN) as RI1'.
    set (h1 := ir_hold (pullr c r)) in *.
    zs. rewrite EI1. destruct (CK_range _ _ _ _ _ _ _ _ HD') as [RI1 RN1]. fold h1 in RI1, RN1.
    set (i1 := dec_idx1 n h1) in *. set (e1 := code_at s p i1) in *. pose proof (code_bits_range e1) as RB1. pose proof (code_w_range e1) as RW1.
    pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i1 CPO RI1 ltac:(lia)) as CPR1.

    zs. rewrite (Z.shiftl_mul_pow2 i1 2) by lia. change (2^2) with 4. zs. zs. br_true.
    zs. zs. zs. zs. zs. zs. rewrite xor_guard1 by lia. zs. zs. zs.
    zstep. first [br_true | if_true].

    zs. rewrite (Z.shiftl_mul_pow2 i1 2) by lia. change (2^2) with 4. zs. zs. zs.
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i1 0 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p +
      i1 * 4) HA IN' ltac:(lia) CPO RI1 ltac:(lia) ltac:(lia)) as RD.
    zs. clear RD. zs. if_false.
    zs. zs. zs.
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i1 3 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p +
      i1 * 4 + 3) HA IN' ltac:(lia) CPO RI1 ltac:(lia) ltac:(lia)) as RD.
    zs. clear RD. zs. if_false.
    pose proof (code_rd_valA (ALLOC := ALLOC) m (ix_L X) s p i1 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i1 * 4
      + 2)) MI Gc CPO RI1 ltac:(f_equal; lia)) as RD.
    fold e1 in RD. zs. rewrite zx16_small by (pose proof (code_val_range e1); lia). clear RD.
    pose proof (code_rd_loA (ALLOC := ALLOC) m (ix_L X) s p i1 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i1 *
      4)) MI Gc CPO RI1 ltac:(f_equal; lia)) as RD.
    fold e1 in RD. zs. rewrite zx16_small by (pose proof (code_lo_range e1); lia). clear RD.
    zs. zs. rewrite code_w_or_step. zs. zs. rewrite code_w_bits.
    zstep. br_cases K3.
    *
      assert (K3' : code_bits (code_at s p (dec_idx1 n (ir_hold (pullr c r)))) <= ir_bits (pullr c r)) by (fold h1; fold i1; fold e1; rewrite E6'; lia).
      rewrite (DC_found k p (dec_idx1 n) code_bits s c (pullr c r)) by exact K3'.
      destruct (CK_found _ _ _ _ _ _ _ _ HD' K3') as [_ ->].
      apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split; [reflexivity|]. split; [exact K3'|]. split; [subst i1 h1; exact RI1|].
      split; [exact HREGS1|]. split; [exact HPL1|]. split; [eapply (ILOOPV_intro RT); try reflexivity; [exact HMEM| exact HA]|].
      unfold hide in RH1. unfold len_Q1. hred. subst e1 i1 h1 p n.
      repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia ].
    *
      assert (K3' : ir_bits (pullr c r) < code_bits (code_at s p (dec_idx1 n (ir_hold (pullr c r))))) by (fold h1; fold i1; fold e1; rewrite E6'; lia).
      unfold hide in RH1.
      eapply (IH X s c r0 (pullr c r) rf Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply (ILOOPV_intro RT); try reflexivity; [exact HMEM| exact HA]
        | unfold len_L1; hred; subst e1 i1 h1 p n; repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia ]
        | exact XO | exact HS | exact HREGS1 | exact HPL1 | exact HAV0 | exact HB0 | exact (PATG_pulledA X s c r (pullr c r) HP (proj1 (proj2 (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)))))
        | exact RN | exact CPO | exact K3' | exact HD' ]. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma lenG_lvl1 : forall X s c r rf Σ q ms,
  ILOOPV RT X (mkW s c r) Σ PC_LEN_D q ms -> LD X s r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) ->
  0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  dchk 8 c (dec_idx1 (is_lenbits s)) code_bits (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r = Some rf ->
  evt bsegs (DECGqv X Σ s c r (DECODE_k 8 (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits (mkW s c r)) rf
               (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits PC_LEN_J1 (len_Q1 X s r)) ms.
Proof.
  intros X s c r rf Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HE XO HS HREGS HP RN CPO HD.
  destruct HL as (m & -> & HMEM & HA). unfold LD in HE. hred_in HE.
  destruct HE as (E11 & E16 & E26 & E14 & E23 & E10 & E1). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. frame_pin328 FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_hasw] in Pwin.
  pose proof (Rin (ir_next r)) as RBy.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(clear - Rp Rl Rpl Pout; lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *.
  pose proof (dec_idx1_land n (ir_hold r) ltac:(lia) RN) as EI0. pose proof (dec_idx1_range n (ir_hold r) ltac:(lia) RN) as RI0'.
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI0 RN0]. pose proof (ones_range15 n RN) as RMK.
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p 0 CPO ltac:(lia) ltac:(lia)) as CPR0.
  zhide.
  unfold PC_LEN_D.

  zs. br_true.
  zs. zs. zs. rewrite clang_mask32 by lia. zs. rewrite EI0.
  set (i0 := dec_idx1 n (ir_hold r)) in *. set (e0 := code_at s p i0) in *.
  pose proof (code_bits_range e0) as RB0. pose proof (code_w_range e0) as RW0. pose proof (cp_addr_bnd (ALLOC := ALLOC)
    (ix_L X) p i0 CPO RI0 ltac:(lia)) as CPR.

  zs. rewrite (Z.shiftl_mul_pow2 i0 2) by lia. change (2^2) with 4. zs. zs. br_true.
  zs. zs. zs. rewrite xor_guard by lia.
  replace (0 <? cp_addr haII (ix_L X) p) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  zs. first [br_true | if_true].

  zs. zs. zs. zs. zs. zs. zs. zs. zs. rewrite ?land_u32_small by lia. rewrite (shl32_shr29 (ir_have r)) by lia.

  zs. rewrite (Z.shiftl_mul_pow2 i0 2) by lia. change (2^2) with 4. zs. zs. zs.
  pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i0 0 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i0
    * 4) HA IN' ltac:(lia) CPO RI0 ltac:(lia) ltac:(lia)) as RD.
  zs. clear RD. zs. if_false.
  zs. zs. zs.
  pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i0 3 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i0
    * 4 + 3) HA IN' ltac:(lia) CPO RI0 ltac:(lia) ltac:(lia)) as RD.
  zs. clear RD. zs. if_false.
  pose proof (code_rd_valA (ALLOC := ALLOC) m (ix_L X) s p i0 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i0 * 4 +
    2)) MI Gc CPO RI0 ltac:(f_equal; lia)) as RD.
  fold e0 in RD. zs. rewrite zx16_small by (pose proof (code_val_range e0); lia). clear RD.
  pose proof (code_rd_loA (ALLOC := ALLOC) m (ix_L X) s p i0 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i0 * 4))
    MI Gc CPO RI0 ltac:(f_equal; lia)) as RD.
  fold e0 in RD. zs. rewrite zx16_small by (pose proof (code_lo_range e0); lia). clear RD.
  zs. zs. rewrite code_w_or_step. zs. zs. rewrite code_w_bits.
  zstep. br_cases K.
  -
    rewrite (DC_found 8 p (dec_idx1 n) code_bits s c r) by (fold i0; fold e0; lia).
    destruct (CK_found _ _ _ _ _ _ _ _ HD ltac:(fold i0; fold e0; lia)) as [_ ->].
    apply evt_done. left. eexists r, _. split; [reflexivity|]. split; [reflexivity|]. split; [fold i0; fold e0; lia|]. split; [exact RI0|].
    split; [exact HREGS|]. split; [unfold hide in RH; exact (pulled_refl r Rh (conj RB RH))|].
    split; [eapply (ILOOPV_intro RT); try reflexivity; [exact HMEM| exact HA]|].
    unfold len_Q1. hred. fold p. fold n. fold i0. fold e0. repeat split; try reflexivity; ireg.
  - assert (K' : ir_bits r < code_bits (code_at s p (dec_idx1 n (ir_hold r)))) by (fold i0; fold e0; exact K).
    unfold hide in RH.
    eapply (lenG_loop1 8%nat X s c r r rf Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply (ILOOPV_intro RT); try reflexivity; [exact HMEM| exact HA]
      | unfold len_L1; hred; fold p n; fold i0; fold e0; repeat split; try reflexivity; ireg
      | exact XO | exact HS | exact HREGS | apply pulled_refl; [exact Rh| exact (conj RB RH)] | lia | lia | exact HP | exact RN | exact CPO | exact K' | exact HD ].
Qed.

Lemma lenG_direct : forall X s c r0 r1 Σ q ms,
  ILOOPV RT X (mkW s c r0) Σ PC_LEN_J1 q ms -> len_Q1 X s r0 r1 q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r0) ->
  ir_in r1 = ir_in r0 -> ir_out r1 = ir_out r0 -> ir_put r1 = ir_put r0 -> ir_left r1 = ir_left r0 -> ir_ret r1 = ir_ret r0 -> 0 <= ir_next r1 ->
  0 <= ir_put r0 <= Z.of_nat (length (ix_rest0 X)) ->
  len_two (code_op (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)))) = false ->
  evt bsegs (fun ms' => exists q', ILOOPV RT X (mkW s c r1) Σ PC_LEN_T q' ms'
                                   /\ len_QT X (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) r1 q') ms.
Proof.
  intros X s c r0 r1 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP EI EO EP EL ER RN1 RPUT TWO.
  destruct HL as (m & -> & HMEM & HA).
  unfold len_Q1 in HQ. hred_in HQ. destruct HQ as (E12 & E29 & E30 & E15 & E5 & E23 & E31 & E6 & E7 & E28 & E11 & E16 & E17 & E1). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. frame_pin328 FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
  set (p := is_lencode s) in *. set (i := dec_idx1 (is_lenbits s) (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_op_range e) as ROP. pose proof (code_w_range e) as RW.
  pose proof (len_two_cases _ ROP TWO) as K16.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN_J1.
  zs. rewrite code_w_op. zs. zs. zs. br_cases K.
  2:{ exfalso. pose proof (proj2 (opm1_u64 _ ROP) K16) as K'. clear - K K'. lia. }
  zs. zs. zs. zs.
  unfold hide in Pwin.
  apply evt_done. eexists. split; [eapply (ILOOPV_intro RT); try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold len_QT. hred. repeat split; try reflexivity; ireg. }
  rewrite <- EI, <- EO, <- EP, <- EL, <- ER in FRM. rewrite <- EP in OUT.
  (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 RPUT EI EO EP EL ER TWO p; ma_close_imemv RT AF m c).
Qed.

Definition len_L2 (X : ictx) (s : inflate_state) (last : Z) (r1 r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h17 q = wz 1
  /\ h20 q = wz (Z.ones (code_bits last + code_op last)) /\ h30 q = wz (code_bits last) /\ h29 q = wz (code_w last ≫ 8) /\ h19 q = wz (code_val last)
  /\ h28 q = wz (il_NI (ix_L X) + ir_next r1) /\ h6 q = wz (ir_have r1) /\ h7 q = wz (8 * ir_have r1)
  /\ h5 q = wz (ir_bits r1) /\ h15 q = wz (ir_bits r1)
  /\ h25 q = wz (ir_bits r) /\ h23 q = wz (ir_hold r) /\ h14 q = wz (ir_have r) /\ h11 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h22 q = wz (code_bits last + ir_bits r1 - ir_bits r).

Lemma lenG_loop2 : forall k X s c r1 r rf last Σ q ms,
  ILOOPV RT X (mkW s c r) Σ PC_LEN_L2g q ms -> len_L2 X s last r1 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r1 r -> 0 <= ir_have r1 < 2^31 -> 0 <= ir_bits r1 -> PATG X (mkW s c r) ->
  cp_ofs_ok (is_lencode s) -> code_bits last + code_op last <= 31 ->
  ir_bits r < dec_need2 last (code_at s (is_lencode s) (dec_idx2 last (ir_hold r))) ->
  dchk k c (dec_idx2 last) (dec_need2 last) (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r = Some rf ->
  evt bsegs (DECGhv X Σ s c r1 (DECODE_k k (is_lencode s) (dec_idx2 last) (dec_need2 last) (mkW s c r)) rf
               (is_lencode s) (dec_idx2 last) (dec_need2 last) PC_LEN_J2 (len_Q2 X s last r1)) ms.
Proof.
  induction k as [|k IH]; intros X s c r1 r rf last Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS HPL1 HAV1 HB1 HP CPO K31 HB HD.
  { exfalso. exact (CK_short0 _ _ _ _ _ _ _ HD HB). }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pwin.
  apply (id : _ -> hide _) in Pwin.
  destruct HL as (m & -> & HMEM & HA). unfold len_L2 in HQ. hred_in HQ.
  destruct HQ as (E1 & E16 & E17 & E20 & E30 & E29 & E19 & E28 & E6 & E7 & E5 & E15 & E25 & E23 & E14 & E11 & E26). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. frame_pin328 FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r1 r HPL1) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r1 r HPL1) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  unfold iin in IN.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *.
  pose proof (code_op_range last) as ROP. pose proof (code_val_range last) as RVAL. pose proof (code_bits_range last) as RBITS. pose proof (code_w_range last) as RWL.
  pose proof (ones_range31 (code_bits last + code_op last) ltac:(lia)) as RMK2. set (mk2 := Z.ones (code_bits last + code_op last)) in *.
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI0 RN0].
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p 0 CPO ltac:(lia) ltac:(lia)) as CPR0.
  zhide. unfold PC_LEN_L2g.
  zstep. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (DC_dry k p (dec_idx2 last) (dec_need2 last) s c r) by lia.
      pose proof (CK_dry _ _ _ _ _ _ _ _ HD HB H0) as ->.
      zs. zs.
      zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      unfold hide in Pwin. unfold hide in RH.
      apply evt_done. right. exists r. split; [reflexivity|]. split; [exact HPL1|].
      replace (il_NI (ix_L X) + ir_next r1 + ir_have r1) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
      frame_recast328 FRM.
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 Rp Rpl Rl HAV RB RH RBy Rn Rh Rnh CPO K31 p H0 PC1 PC2 PC3 PC4 PC5 HAV1 HB1; ma_close_imeml RT AF m c).
      all: ireg. }

  pose proof (CK_pull _ _ _ _ _ _ _ _ HD HB ltac:(lia)) as HD'.
  rewrite (DC_pull k p (dec_idx2 last) (dec_need2 last) s c r) by lia.
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r1 r HREGS HB1 HPL1 ltac:(lia) ltac:(lia)) as (HREGS2 & HPL2 & E1 & E2 & E5' & E6' & E3 & E4 & E7' & E8 & E9 & RH2).
  pose proof (hold64_of_pull _ _ RH2 ltac:(lia)) as RH2'.
  pose proof (PATG_pulledA X s c r (pullr c r) HP (proj1 (proj2 (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia))))) as HP2.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in RH2.
  zs. zs. zs. br_true. zs. zs. br_true.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y10 y13 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LEN_P2) fc rv mm ro)) end).
  { intros y10 y13. unfold PC_LEN_P2.
    zs.
    pose proof (u8ro_read bsegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    unfold hide in RH2.
    replace (arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r + ir_hold r) with (ir_hold (pullr c r)) by lia.
    pose proof (land_ones_le (ir_hold (pullr c r)) (code_bits last + code_op last) ltac:(lia)) as RHM3. fold mk2 in RHM3.
    assert (EI3 : (Z.land (ir_hold (pullr c r)) mk2 ≫ code_bits last) + code_val last = dec_idx2 last (ir_hold (pullr c r))) by (unfold mk2; rewrite dec_idx2_clang by lia; reflexivity).
    set (h2 := ir_hold (pullr c r)) in *.
    zs. set (hm3 := Z.land h2 mk2) in *.
    pose proof (shiftr_le hm3 (code_bits last) ltac:(lia) ltac:(lia)) as RSH3.
    zs. rewrite (srlw_small hm3 (code_bits last)) by lia. set (sh3 := hm3 ≫ code_bits last) in *.
    zs. rewrite EI3.
    destruct (CK_range _ _ _ _ _ _ _ _ HD') as [RI3 RN3]. fold h2 in RI3, RN3.
    set (i3 := dec_idx2 last h2) in *. set (e3 := code_at s p i3) in *. pose proof (code_bits_range e3) as RB3. pose proof (code_w_range e3) as RW3.
    assert (EN3 : dec_need2 last e3 = code_bits last + code_bits e3) by (unfold dec_need2; rewrite wrap32_id by lia; reflexivity).
    pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i3 CPO RI3 ltac:(lia)) as CPR3.
    zs. zs. rewrite (zext32_x4 i3) by lia. zs. zs. br_true.

    zs. zs. zs. zs. zs. rewrite ?(land_u32_small i3), ?(shl32_shr32 i3) by lia. zs. zs. rewrite xor_guard1 by lia. zs. zs. zs.
    zstep. first [br_true | if_true].

    zs. rewrite (Z.shiftl_mul_pow2 i3 2) by lia. change (2^2) with 4. zs. zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ mc (ix_L X) p i3 0 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p
        + i3 * 4) (AM mc MU WM) IN' ltac:(lia) CPO RI3 ltac:(lia) ltac:(lia)) as RD end.
    zs. clear RD. zs. if_false.
    zs. zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ mc (ix_L X) p i3 3 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p
        + i3 * 4 + 3) (AM mc MU WM) IN' ltac:(lia) CPO RI3 ltac:(lia) ltac:(lia)) as RD end.
    zs. clear RD. zs. if_false.
    gc_at Gc MU.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (code_rd_valA (ALLOC := ALLOC) mc (ix_L X) s p i3 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i3
        * 4 + 2)) ltac:(assumption) Gc1 CPO RI3 ltac:(f_equal; lia)) as RD end.
    fold e3 in RD. zs. rewrite zx16_small by (pose proof (code_val_range e3); lia). clear RD.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (code_rd_loA (ALLOC := ALLOC) mc (ix_L X) s p i3 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i3 *
        4)) ltac:(assumption) Gc1 CPO RI3 ltac:(f_equal; lia)) as RD end.
    fold e3 in RD. zs. rewrite zx16_small by (pose proof (code_lo_range e3); lia). clear RD Gc1.
    zs. zs. rewrite code_w_or_step. zs. zs. rewrite code_w_bits. zs.
    zstep. br_cases K3.
    *
      assert (K3' : dec_need2 last (code_at s p (dec_idx2 last (ir_hold (pullr c r)))) <= ir_bits (pullr c r)) by (fold h2; fold i3; fold e3; rewrite EN3, E6'; lia).
      rewrite (DC_found k p (dec_idx2 last) (dec_need2 last) s c (pullr c r)) by exact K3'.
      destruct (CK_found _ _ _ _ _ _ _ _ HD' K3') as [_ ->].
      unfold hide in Pwin. unfold hide in RH2.
      apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split; [reflexivity|]. split; [exact K3'|]. split; [subst i3 h2; exact RI3|].
      split; [exact HREGS2|]. split; [exact HPL2|]. split; [eapply (ILOOPV_intro RT); try reflexivity; [| exact (AM _ MU WM)]|].
      2:{ unfold len_Q2. hred. subst e3 i3 sh3 hm3 h2. fold p. repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia ]. }
      subst e3 i3 sh3 hm3 h2. pullr_rw c r.
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 Rp Rpl Rl HAV RB RH RBy Rn Rh Rnh CPO K31 p NXT RI3 RN3; ma_close_imemv RT AF m c).
      all: try (pullr_rw c r; ireg).
    *
      assert (K3' : ir_bits (pullr c r) < dec_need2 last (code_at s p (dec_idx2 last (ir_hold (pullr c r))))) by (fold h2; fold i3; fold e3; rewrite EN3, E6'; lia).
      unfold hide in Pwin. unfold hide in RH2.
      eapply (IH X s c r1 (pullr c r) rf last Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply (ILOOPV_intro RT); try reflexivity; [| exact (AM _ MU WM)]
        | unfold len_L2; hred; subst e3 i3 sh3 hm3 h2; fold p; fold mk2; repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia ]
        | exact XO | exact HS | exact HREGS2 | exact HPL2 | exact HAV1 | exact HB1 | exact HP2 | exact CPO | exact K31 | exact K3' | exact HD' ].
      subst e3 i3 sh3 hm3 h2. pullr_rw c r.
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 Rp Rpl Rl HAV RB RH RBy Rn Rh Rnh CPO K31 p NXT RI3 RN3; ma_close_imemv RT AF m c).
      all: try (pullr_rw c r; ireg). }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma lenG_lvl2 : forall X s c r0 r1 rf Σ q ms,
  ILOOPV RT X (mkW s c r0) Σ PC_LEN_J1 q ms -> len_Q1 X s r0 r1 q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r0) ->
  REGS c r1 -> pulled r0 r1 ->
  0 <= dec_idx1 (is_lenbits s) (ir_hold r1) < ctab_size (is_lencode s) -> cp_ofs_ok (is_lencode s) ->
  forall last, last = code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) ->
  len_two (code_op last) = true -> code_bits last <= ir_bits r1 -> code_bits last + code_op last <= 31 ->
  dchk 8 c (dec_idx2 last) (dec_need2 last) (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r1 = Some rf ->
  evt bsegs (DECGhv X Σ s c r1 (DECODE_k 8 (is_lencode s) (dec_idx2 last) (dec_need2 last) (mkW s c r1)) rf
               (is_lencode s) (dec_idx2 last) (dec_need2 last) PC_LEN_J2 (len_Q2 X s last r1)) ms.
Proof.
  intros X s c r0 r1 rf Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP
         HREGS HPL RI CPO last ELAST TWO KB K31 HD.
  pose proof HREGS as (RNX & RHV & RNH & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Zg_infl_defs.pulled_eqs r0 r1 HPL) as (EP & EL & EI & EO & ER).
  assert (HAV1 : 0 <= ir_have r1 < 2^31) by (destruct (PATG_bufsA X s c r1 (PATG_pulledA X s c r0 r1 HP HPL)) as (Pi & Pi1 & _); rewrite Pi in RNH; lia).
  destruct HL as (m & -> & HMEM & HA).
  unfold len_Q1 in HQ. hred_in HQ. destruct HQ as (E12 & E29 & E30 & E15 & E5 & E23 & E31 & E6 & E7 & E28 & E11 & E16 & E17 & E1).
  subst x12 x29 x30 x15 x5 x23 x31 x6 x7 x28 x11 x16 x17 x1. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. frame_pin328 FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
  assert (RPUT : 0 <= ir_put r0 <= Z.of_nat (length (ix_rest0 X))) by (rewrite <- EP, <- Pout; lia).
  set (p := is_lencode s) in *. set (i := dec_idx1 (is_lenbits s) (ir_hold r1)) in *. rewrite <- ELAST in *.
  pose proof (code_op_range last) as ROP. pose proof (code_val_range last) as RVAL. pose proof (code_bits_range last) as RBITS. pose proof (code_w_range last) as RWL.
  pose proof (len_two_true _ ROP TWO) as K15.
  pose proof (Zg_infl_defs.REGS_hold64 c r1 HREGS) as RH64.
  pose proof (Rin (ir_next r1)) as RBy. apply (id : _ -> hide _) in RH.
  unfold iin in IN.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p 0 CPO ltac:(lia) ltac:(lia)) as CPR0.
  zhide. unfold PC_LEN_J1.
  zs. rewrite code_w_op. zs. zs. zs. br_cases K0.
  { exfalso. first [clear - K0 K15; lia | apply (proj1 (opm1_u64 _ ROP)) in K0; lia]. }
  zs. zs. rewrite code_w_ge000 by lia. zs. first [br_true | if_true].
  zs. rewrite code_w_op. zs. zs. zs. br_true.
  zs. rewrite code_w_val.
  pose proof (ones_range31 (code_bits last + code_op last) ltac:(lia)) as RMK2.
  pose proof (land_ones_le (ir_hold r1) (code_bits last + code_op last) ltac:(lia)) as RHM.
  zs. zs. zs. rewrite clang_mask32 by lia. set (mk2 := Z.ones (code_bits last + code_op last)) in *.
  zs. set (hm := Z.land (ir_hold r1) mk2) in *.
  pose proof (shiftr_le hm (code_bits last) ltac:(lia) ltac:(lia)) as RSH.
  zs. rewrite (srlw_small hm (code_bits last)) by lia. set (sh := hm ≫ code_bits last) in *.
  zs.
  assert (EI2 : sh + code_val last = dec_idx2 last (ir_hold r1)) by (rewrite dec_idx2_clang by lia; reflexivity).
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI2 RN2].
  zs. zs. rewrite (zext32_x4 (sh + code_val last)) by lia. rewrite EI2.
  set (i2 := dec_idx2 last (ir_hold r1)) in *. set (e2 := code_at s p i2) in *. pose proof (code_bits_range e2) as RB2. pose proof (code_w_range e2) as RW2.
  assert (EN2 : dec_need2 last e2 = code_bits last + code_bits e2) by (unfold dec_need2; rewrite wrap32_id by lia; reflexivity).
  rewrite EN2 in *.
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i2 CPO RI2 ltac:(lia)) as CPR2.
  zs. zs. br_true. zs. zs. rewrite xor_guard1 by lia. zs. first [br_true | if_true].
  zs. rewrite ?(land_u32_small i2), ?(shl32_shr32 i2) by lia.

  zs. zs. zs. zs.

  zs. rewrite (Z.shiftl_mul_pow2 i2 2) by lia. change (2^2) with 4. zs. zs. zs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ mc (ix_L X) p i2 0 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p +
      i2 * 4) (AM mc MU WM) IN' ltac:(lia) CPO RI2 ltac:(lia) ltac:(lia)) as RD end.
  zs. clear RD. zs. if_false.
  zs. zs. zs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ mc (ix_L X) p i2 3 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p +
      i2 * 4 + 3) (AM mc MU WM) IN' ltac:(lia) CPO RI2 ltac:(lia) ltac:(lia)) as RD end.
  zs. clear RD. zs. if_false.
  gc_at Gc MU.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (code_rd_valA (ALLOC := ALLOC) mc (ix_L X) s p i2 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i2 *
      4 + 2)) ltac:(assumption) Gc1 CPO RI2 ltac:(f_equal; lia)) as RD end.
  fold e2 in RD. zs. rewrite zx16_small by (pose proof (code_val_range e2); lia). clear RD.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (code_rd_loA (ALLOC := ALLOC) mc (ix_L X) s p i2 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i2 *
      4)) ltac:(assumption) Gc1 CPO RI2 ltac:(f_equal; lia)) as RD end.
  fold e2 in RD. zs. rewrite zx16_small by (pose proof (code_lo_range e2); lia). clear RD Gc1.
  zs. zs. rewrite code_w_or_step. zs. zs. rewrite code_w_bits. zs.
  zstep. br_cases K.
  -
    rewrite (DC_found 8 p (dec_idx2 last) (dec_need2 last) s c r1) by (fold i2; fold e2; rewrite EN2; lia).
    destruct (CK_found _ _ _ _ _ _ _ _ HD ltac:(fold i2; fold e2; rewrite EN2; lia)) as [_ ->].
    unfold hide in Pwin.
    apply evt_done. left. eexists r1, _. split; [reflexivity|]. split; [reflexivity|]. split; [fold i2; fold e2; rewrite EN2; lia|]. split; [exact RI2|].
    split; [exact HREGS|]. split; [unfold hide in RH; exact (pulled_refl r1 RHV (conj RB RH))|].
    split; [eapply (ILOOPV_intro RT); try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold len_Q2. hred. fold p. fold i2. fold e2. repeat split; try reflexivity; ireg. }
    rewrite <- EI, <- EO, <- EP, <- EL, <- ER in FRM. rewrite <- EP in OUT.
    (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 RPUT EI EO EP EL ER RB RH RBy RHV RNX RNH RI CPO KB K31 TWO ELAST last p; ma_close_imemv RT AF m c).
  -
    assert (K' : ir_bits r1 < dec_need2 last (code_at s p (dec_idx2 last (ir_hold r1)))) by (fold i2; fold e2; rewrite EN2; lia).
    unfold hide in Pwin. unfold hide in RH.
    eapply (lenG_loop2 8%nat X s c r1 r1 rf last Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply (ILOOPV_intro RT); try reflexivity; [| exact (AM _ MU WM)]
      | unfold len_L2; hred; fold p; fold mk2; fold i2; fold e2; repeat split; try reflexivity; ireg
      | exact XO | exact HS | exact HREGS | exact (pulled_refl r1 RHV (conj RB RH)) | exact HAV1 | lia
      | exact (PATG_pulledA X s c r0 r1 HP HPL) | exact CPO | exact K31 | exact K' | exact HD ].
    rewrite <- EI, <- EO, <- EP, <- EL, <- ER in FRM. rewrite <- EP in OUT.
    (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 RPUT EI EO EP EL ER RB RH RBy RHV RNX RNH RI CPO KB K31 TWO ELAST last p; ma_close_imemv RT AF m c).
Qed.

Lemma lenG_j2 : forall X s c r1 r2 last Σ q ms,
  ILOOPV RT X (mkW s c r2) Σ PC_LEN_J2 q ms -> len_Q2 X s last r1 r2 q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r2) ->
  0 <= dec_idx2 last (ir_hold r2) < ctab_size (is_lencode s) -> cp_ofs_ok (is_lencode s) ->
  code_bits last <= ir_bits r2 <= 63 -> 0 <= ir_hold r2 < 2^64 -> 0 <= ir_bits r1 <= 63 -> code_bits last + code_op last <= 31 ->
  0 <= ir_put r2 <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q', ILOOPV RT X (mkW (iset_back s (code_bits last)) c (ddrop r2 (code_bits last))) Σ PC_LEN_T q' ms'
                                   /\ len_QT X (code_at s (is_lencode s) (dec_idx2 last (ir_hold r2))) (ddrop r2 (code_bits last)) q') ms.
Proof.
  intros X s c r1 r2 last Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP RI CPO RB RH RB1 K31 RPUT.
  destruct HL as (m & -> & HMEM & HA).
  unfold len_Q2 in HQ. hred_in HQ. destruct HQ as (E12 & E22 & E25 & E23 & E14 & E15 & E26 & E30 & E29 & E1).
  subst x12 x22 x25 x23 x14 x15 x26 x30 x29 x1. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. frame_pin328 FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
  set (p := is_lencode s) in *. set (i := dec_idx2 last (ir_hold r2)) in *. set (e := code_at s p i) in *.
  pose proof (code_op_range e) as ROP. pose proof (code_bits_range e) as RBITS. pose proof (code_w_range e) as RWE.
  pose proof (code_bits_range last) as RLB. pose proof (code_op_range last) as RLO. pose proof (code_w_range last) as RWL.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r2) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN_J2.

  zs. zs. zs. if_true.
  zs. rewrite code_w_op. zs. rewrite ?subw_land64 by lia. zs. rewrite code_w_g31 by lia. zs. rewrite (land63_small (code_bits last)) by lia. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  unfold hide in Pwin.
  apply evt_done. eexists. split; [eapply (ILOOPV_intro RT); try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold len_QT, ddrop. hred. ired. fold p. fold i. fold e. repeat split; try reflexivity; ireg. }
  unfold ddrop. ired.
  (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB Pin Pin1 Pwin PwbP Pout Pout1 RPUT RB RH RI CPO K31 last p; ma_close_imemv RT AF m c).
  all: try first [apply le4_swrap32_r | reflexivity].
Qed.
End A_LENG.
