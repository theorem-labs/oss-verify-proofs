(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                             md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                           md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [P4        ]             r9b's LENGTH (raw path, zlib skip, gzip NEEDBITS 32 + trailer length check) re-walked at
   the RT-both PCs over        's base-b1 (                            s2); arm_LENGTH_okG's statement unchanged. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lengthA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lengthA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lengthA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LIT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENGTH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_HDR.   (* [P4        ] r00, qualified *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_gz_pure.   (* [P4        ] lgz_res, arm_LENGTH_gz *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_lvkitA.   (* [P4        ] lv_close_imeml: the hybrid leave frame *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Section A_LENGTH.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** [P4        ] LENGTH's skip at RT-both (r9b's W5A lengthA_skip, re-walked at the RT-both PCs,         ..): the
    wrap word's shadow and load (       ..       ), bnez to the flags test (       ; the flags address from frame slot
    448), else DONE (       ); flags' shadow and load (..       ), bnez to the trailer (       ), else DONE; DONE stores
    the mode and leaves. wrap 5..7 is split into its three literals: zs at RT-both does not decide `bnez` on the
    symbolic wrap word. *)
Lemma lengthB_skip0 : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_LENGTH x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = LENGTH -> is_wrap s = 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM W0.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_LENGTH_skip s c r (or_introl W0)). unfold done_w.
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold LENGTH; lia).
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear HCORE HWF HWB Pfl Pgz RH Rin PHW.
  iarm_open HL. fold (iin m X) in IN. ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_LENGTH.
  rewrite W0 in GA.
  (* [B14 build b5zr10] g-residue             1.4 B loads the flags pointer (                       ) between the wrap
     load and its bnez; 1.3.1 loaded it after the branch *)
  zs. zs. zs. zs. zs. if_true. zs. zs. zs. if_false.
  zs. zs. zs. zs. if_false. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. zs. zs. zs. zs. if_true.
  assert (HWBl : is_window_blk s <> None -> is_wbits s = ix_wb X) by (intros _; exact Pwb).
  apply evt_done. split.
  + cbn [IPOST]. eapply ILEAVE_intro; unfold iset_mode, irset_ret; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    lv_close_imeml RT AF m c.
    all: ireg.
  + cbn [wof]. unfold hide in Pisr. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr| bk_keep].
Qed.

Lemma lengthB_skipz : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_LENGTH x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = LENGTH -> 5 <= is_wrap s <= 7 -> is_flags s = 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM WR F0.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_LENGTH_skip s c r (or_intror F0)). unfold done_w.
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold LENGTH; lia).
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear HCORE HWF HWB Pfl Pgz RH Rin PHW.
  iarm_open HL. fold (iin m X) in IN. ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_LENGTH.
  rewrite F0 in GA.
  assert (HWBl : is_window_blk s <> None -> is_wbits s = ix_wb X) by (intros _; exact Pwb).
  assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia.
  destruct Hw as [EW|[EW|EW]]; rewrite EW in GA;
  ( zs; zs; zs; zs; zs; if_true; zs; zs; zs; if_true;
    zs; zs; zs; zs; if_true; zs; zs; if_false;
    zs; zs; zs; zs; if_false; zs; zs;
    pose proof (xo_os _ XO) as XOS; unfold apart in XOS; ix_sepS XO; zs; clear XOS XSEP;
    zs; zs; zs; zs; zs; if_true;
    apply evt_done; split;
    [ cbn [IPOST]; eapply ILEAVE_intro; unfold iset_mode, irset_ret; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)];
      lv_close_imeml RT AF m c; ireg
    | cbn [wof]; unfold hide in Pisr; eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr| bk_keep] ]).
Qed.

(** [P4        ] LENGTH at a gzip stream at RT-both: NEEDBITS 32's loop (        ..        ), the same instruction
    shape as CHECK's loop (        ..        , W5B checkG_loop) with registers renamed: have a2, next+1 t1, shift a6,
    bits t0 / a3, load pointer a7, the pre-NEEDBITS bits / have in t4 / t3; the UBSan pointer-overflow guard (       )
    and its trap (       ) as in CHECK's. The dry leave (have = 0) is        , one jump before the common             .
    w14 is the wrap word, carried to the trailer test (never read in the loop). *)
Definition PC_LEN_L : Z := 0xa3698.
Definition PC_LEN_P : Z := 0xa36c4.
Definition PC_LEN_J : Z := 0xa370c.

Definition LNL (X : ictx) (w14 : word) (r0 r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h14 q = w14 /\ h29 q = wz (ir_bits r0) /\ h28 q = wz (ir_have r0)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h17 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h5 q = wz (ir_bits r) /\ h13 q = wz (ir_bits r) /\ h12 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).

Definition LNQ (X : ictx) (w14 : word) (r1 : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h14 q = w14 /\ h15 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h5 q = wz (ir_bits r1) /\ h13 q = wz (ir_bits r1) /\ h12 q = wz (ir_have r1) /\ h23 q = wz (ir_hold r1).

Lemma lengthB_loop : forall f X s c r0 r Σ w14 q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_LEN_L q ms -> LNL X w14 r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  PATG X (mkW s c r) ->
  ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS_k f 32 (mkW s c r)) PC_LEN_J (LNQ X w14)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r Σ w14 [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HPL0 HAV0 HB0 HP HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (Pw & Pwb & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pw, Pwb, Pwin.
  apply (id : _ -> hide _) in Pwin.
  destruct HL as (m & -> & HMEM & HA). unfold LNL in HQ. hred_in HQ.
  destruct HQ as (E1 & E14 & E29 & E28 & E11 & E17 & E5 & E13 & E12 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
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
  pose proof (munch_refl [(ix_spb X, ix_spb X + 568)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (WCF : wclient [(ix_spb X, ix_spb X + 568)] (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X))
    by (intros lo hi x [E|[]] Hx; exact (wclient_Wf RT X Σ XO HS lo hi x (or_introl E) Hx)).
  assert (AM : forall m', munch [(ix_spb X, ix_spb X + 568)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' [(ix_spb X, ix_spb X + 568)] (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact WCF]. }
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  assert (HWBl : is_window_blk s <> None -> is_wbits s = ix_wb X) by (intros _; exact Pwb).
  zhide. unfold PC_LEN_L.
  zs. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f 32 s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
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
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y10 y15 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LEN_P) fc rv mm ro)) end).
  { intros y10 y15. unfold PC_LEN_P. unfold iin in IN.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia. rewrite ?swrap32_small by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia. unfold hide in RH.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
                 | unfold LNL; hred; rewrite E1, E2, E5, E6; repeat split; ireg
                 | exact XO | exact HS | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact (PATG_pulledA X s c r (pullr c r) HP HPL1)
                 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 32 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPk_intro; try reflexivity; [| exact HA].
         eapply IMEMK_regs; [apply IMEMK_of_IMEM; exact HMEM| exact Qi1| exact Qo1| exact Qr1| exact Qp1| exact Ql1].
      -- unfold hide in RH. unfold LNQ. hred. rewrite E1, E2, E5, E6. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

(* [P4        ] zs at RT-both does not decide a branch on a register that holds a state word loaded from memory
   (wz (is_wrap s), wz (is_flags s)): it does not return. The register is `remember`ed first, so zs leaves
   `if negb (bv_eqb v (wz 0)) ..` pending, and this resolves it from the value's range. *)
Ltac bnz_true v Ev R :=
  let K := fresh "K" in
  assert (K : bv_eqb v (wz 0) = false)
    by (clear - Ev R; subst v; apply Bool.not_true_is_false; intro K; apply bv_eqb_eq in K; apply (f_equal bv_unsigned) in K;
        rewrite !unsigned_lit in K by lia; lia);
  rewrite K; cbn [negb]; clear K.

(** [P4        ] from any entry at PC_LENGTH with the home registers (the arm's dispatch entry, and CHECK's
    fall-through into LENGTH) at a gzip stream (wrap 5..7, flags <> 0): the wrap and flags tests, then bits > 31 straight
    to the trailer test (       : next from frame slot 536, have / bits into a2 / a3, then        ), or the loop's set-up
    (        ..        ) and lengthB_loop *)
Lemma lengthB_nbh : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LENGTH q ms -> hhome X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 5 <= is_wrap s <= 7 -> 0 < is_flags s < 65536 ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS 32 (mkW s c r)) PC_LEN_J (LNQ X (wz (is_wrap s)))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HREGS HP WR FR.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0] in Pw, Pwb, Pwin, Pin, Pin1, Pout.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide. unfold PC_LENGTH.
  zs. zs. zs. zs. zs. if_true. zs.
  lazymatch goal with |- context [Some (wz (is_wrap s))] => remember (wz (is_wrap s)) as w14 eqn:Ew14 end.
  zs. zs. bnz_true w14 Ew14 WR.   (* [B14] the flags pointer load sits before this bnez at 1.4 (       ) *)
  zs. zs. zs. zs. if_true. zs.
  remember (wz (is_flags s)) as fv eqn:Efv.
  zs. bnz_true fv Efv FR.
  zs. zs. br_cases K.
  - zs. zs. zs.
    rewrite (Zg_infl_defs.NB_top), (Zg_infl_defs.NB_done 8 32 s c r) by lia.
    apply evt_done. left. eexists r, _. split; [reflexivity| split].
    + eapply ILOOPk_intro; try reflexivity; [exact (IMEMK_of_IMEM _ _ _ HMEM)| exact HA].
    + unfold LNQ. hred. repeat split; reflexivity.
  - zs. zs. zs. zs. zs. zs. zs.
    rewrite Zg_infl_defs.NB_top. unfold hide in RH.
    eapply (lengthB_loop 8%nat X s c r r Σ w14 (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold LNL; hred; repeat split; reflexivity
      | exact XO | exact HS | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact HP | lia
      | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

(** [P4        ] LENGTH's gzip trailer at RT-both, from         (both NEEDBITS exits meet here): wrap & 4, total's
    low 32 bits (lwu from the state at 40, via frame slot 280) against hold (s8); BAD (       : strm->msg, the mode
    BAD stored, next back to frame slot 536, the dispatch        ) or INITBITS + DONE (       , then DONE         and
    the leave). Both operands of `bne s8, a0` are `remember`ed (see bnz_true) and the branch is split by hand. *)
Lemma lengthB_gz_tail : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LEN_J q ms -> LNQ X (wz (is_wrap s)) r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 5 <= is_wrap s <= 7 -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  32 <= ir_bits r ->
  evt bsegs (fun ms' => IPOST RT X Σ (lgz_res s c r) ms' /\ PATG X (wof (lgz_res s c r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP WR GZ HB32.
  destruct HL as (m & -> & HMEM & HA).
  unfold LNQ in HQ. hred_in HQ. destruct HQ as (E1 & E14 & E15 & E5 & E13 & E12 & E23). subst. hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *. clear HMEM.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (left; right; exact GZ).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  assert (ET : bv_unsigned (wz (is_total s)) mod 2 ^ 32 = Z.land (is_total s) 4294967295).
  { rewrite Z_to_bv_unsigned. change (bv_wrap 64 (is_total s)) with (is_total s mod 2^64).
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
    rewrite (Z.mod_eq (is_total s) (2^64)) by lia.
    replace (is_total s - 2 ^ 64 * (is_total s / 2 ^ 64)) with (is_total s + (- (2^32 * (is_total s / 2^64))) * 2^32) by ring.
    rewrite Z.mod_add by lia. reflexivity. }
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear Rin Pfl PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  assert (HWBl : is_window_blk s <> None -> is_wbits s = ix_wb X) by (intros _; exact Pwb).
  unfold lgz_res. rewrite WL4. change (negb (4 =? 0)) with true. cbn [andb].
  zhide.
  unfold PC_LEN_J.
  zs. rewrite WL4. zs. if_true.
  zs. zs. zs. zs. zs. if_true.
  rd_subA GA 48%nat 0%nat 4%nat. zs. clear RD.
  remember (zx32 (wz (is_total s))) as tv eqn:Etv.
  remember (wz (ir_hold r)) as hv eqn:Ehv.
  zs.
  assert (RL : 0 <= Z.land (is_total s) 4294967295 < 2^32)
    by (clear; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
  destruct (bv_eqb hv tv) eqn:K; cbn [negb].
  - assert (KZ : (ir_hold r =? Z.land (is_total s) 4294967295) = true).
    { clear - K Etv Ehv ET RH64 RL. subst hv tv. unfold zx32 in K. rewrite ET in K. apply bv_eqb_eq in K. apply (f_equal bv_unsigned) in K.
      rewrite !unsigned_lit in K by lia. apply Z.eqb_eq. exact K. }
    rewrite KZ. cbn [negb].
    zs. zs. zs. zs. zs. zs.
    zs. zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs. zs. zs. zs. zs. if_true.
    apply evt_done. split.
    + cbn [IPOST]. unfold done_w, RefInflateA_HDR.r00. eapply ILEAVE_intro; unfold iset_mode, irset_ret, irset_bits, irset_hold; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      lv_close_imeml RT AF m c.
      all: ireg.
    + cbn [wof]. unfold done_w, RefInflateA_HDR.r00. unfold hide in Pisr. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr| bk_keep].
  - assert (KZ : (ir_hold r =? Z.land (is_total s) 4294967295) = false).
    { clear - K Etv Ehv ET RH64 RL. subst hv tv. unfold zx32 in K. rewrite ET in K. apply Z.eqb_neq. intro E. rewrite E in K.
      rewrite bv_eqb_refl in K. discriminate K. }
    rewrite KZ. cbn [negb].
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
    zs. zs. zs. zs. zs. if_true.
    zs. zs. zs.
    zs. zs. zs. if_true.
    zs. zs. zs. zs. zs. zs. zs. zs.
    clear SEPNI SEPNO XOS XIS XSEP.
    subst hv.
    apply evt_done. split.
    + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      ma_close_imem RT AF m c.
    + cbn [wof]. unfold hide in Pisr. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr| bk_keep].
Qed.

(** [P4        ] LENGTH at a gzip stream from any home-register entry at PC_LENGTH (the dispatch entry, or CHECK's
    fall-through): NEEDBITS 32 then the trailer's length check *)
Lemma lengthB_gzh : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LENGTH q ms -> hhome X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 5 <= is_wrap s <= 7 -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HH XO HS HREGS HP WR GZ.
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & _).
  rewrite (arm_LENGTH_gz s c r ltac:(lia) ltac:(lia)).
  eapply evt_cut; [exact (lengthB_nbh X s c r Σ q ms HL HH XO HS HREGS HP WR GZ1)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c r r1 HP HPL). }
  rewrite EN.
  destruct (Zg_infl_defs.NBG_run_facts c 32 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB32 & _).
  assert (HP1 : PATG X (mkW s c r1)) by (exact (PATG_pulledA X s c r r1 HP HPL)).
  exact (lengthB_gz_tail X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 WR GZ HB32).
Qed.

(** [P4        ] the same from the arm's dispatch entry *)
Lemma lengthB_gz : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_LENGTH x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = LENGTH -> 5 <= is_wrap s <= 7 -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM WR GZ.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  unfold arm_entry in HL.
  destruct (ILOOPh_of_ILOOP RT X (mkW s c r) Σ PC_LENGTH _ _ _ _ _ ms HL) as (q & HQ & _ & _ & _ & _ & _ & HH).
  exact (lengthB_gzh X s c r Σ q ms HQ HH XO HS HREGS HP WR GZ).
Qed.

(** [P4        ] LENGTH at every wrap / flags PATG allows at RT-both: raw (wrap 0), zlib (flags 0) and gzip (GZF) *)
Lemma arm_LENGTH_okG : forall flush, arm_stmtg RT flush LENGTH PC_LENGTH arm_LENGTH.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HP as (Pw & _ & _ & Pfl & Pgz & _). cbn [w_s w_c w_r] in Pw, Pfl, Pgz.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  destruct Pw as [W0|WR].
  - exact (lengthB_skip0 X s c r Σ x11 x12 ms HL XO HS HW HP HM W0).
  - assert (WR' : 5 <= is_wrap s <= 7) by (destruct WR as [E|[E|E]]; lia).
    destruct Pf0 as [[F0|GZ]|(W0 & _)].
    + exact (lengthB_skipz X s c r Σ x11 x12 ms HL XO HS HW HP HM WR' F0).
    + exact (lengthB_gz X s c r Σ x11 x12 ms HL XO HS HW HP HM WR' GZ).
    + exfalso. lia.
Qed.

End A_LENGTH.
