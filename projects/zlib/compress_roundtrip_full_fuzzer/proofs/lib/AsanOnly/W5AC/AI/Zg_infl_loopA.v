(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_loopA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_loopA.v, source md5
  , mover md5                                  *)
(* reloc-w5rta 051198098edc44cade2d1e52907805ea *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.P.Z_infl_cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateSafeS1 ubsan_halts.Z.RefInflateSafeS2
  ubsan_halts.Z.RefInflateSafeH.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

Definition arm_pc (M : Z) : Z :=
  if M =? HEAD then PC_HEAD else if M =? DICTID then PC_DICTID else if M =? DICT then PC_DICT else if M =? TYPE then PC_TYPE
  else if M =? TYPEDO then PC_TYPEDO else if M =? STORED then PC_STORED else if M =? COPY_ then PC_COPY_ else if M =? COPY then PC_COPY
  else if M =? TABLE then PC_TABLE else if M =? LENLENS then PC_LENLENS else if M =? CODELENS then PC_CODELENS else if M =? LEN_ then PC_LEN_
  else if M =? LEN then PC_LEN else if M =? LENEXT then PC_LENEXT else if M =? DIST then PC_DIST else if M =? DISTEXT then PC_DISTEXT
  else if M =? MATCH then PC_MATCH else if M =? LIT then PC_LIT else if M =? CHECK then PC_CHECK else if M =? LENGTH then PC_LENGTH
  else if M =? DONE then PC_DONE else if M =? BAD then PC_BAD else if M =? MEM then PC_MEM else PC_DEFAULT.

Definition PC_DISP_TAIL : Z := 0x9f638.

Section Loop.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable flush : Z.

Lemma dispatch_tail : forall X s c r Σ (rel PC : Z) (x22 x5 x6 x13 x14 x15 x16 x17 x23 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  ix_ok X -> IΣ RT X Σ -> rel + A_IJUMPTAB = PC -> 0 <= rel < 2^31 -> PC mod 2 = 0 ->
  (is_window_blk s <> None -> ix_hasw X = true) ->
  (is_window_blk s <> None -> is_wbits s = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  IMEMJ X (mkW s c r) m -> ART RT Σ m ->
  evt asegs (fun ms' => exists x11 x12, arm_entry RT X (mkW s c r) Σ PC x11 x12 ms')
    (MS (mkR (wz (il_As (ix_L X) + 8)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 (wz (il_As (ix_L X) + 56)) (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
             (wz rel) (wz A_IJUMPTAB) x13 x14 x15 x16 x17 (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r))
             (wz SHB) x22 x23 (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (il_NI (ix_L X) + ir_next r))
             (wz (ir_have r)) (wz (il_As (ix_L X) + 28)) (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) (wz (il_As (ix_L X) + 108)))
        F (wz PC_DISP_TAIL) fc None m (seg_rom asegs)).
Proof.
  intros X s c r Σ rel PC x22 x5 x6 x13 x14 x15 x16 x17 x23 F fc m XO HS EPC RR PCE HW HWB PR HMEM HA.
  pose proof HMEM as ((v488 & v504 & j0 & j112 & j512 & j520 & FRM) & _ & _ & _ & _ & _ & _ & _ & MI & _ & _).
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  ix_open XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (munch_refl [(ix_spb X, ix_spb X + 536)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(ix_spb X, ix_spb X + 536)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ (ix_lo X) HA ltac:(lia) MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold PC_DISP_TAIL, A_IJUMPTAB in *.
  (* [A14]                  / add / srl a2,t2 / sd 504 / srl a2,t6 / sd 488 / jr: 1.4 sets both dispatch slots
     (1.3.1 kept head >> 3 in ra and set only 504): 7 steps *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite EPC. rewrite (ret_pc_even PC) by lia.
  apply evt_done. exists (wz PC), (wz (Z.shiftr (il_As (ix_L X) + 108) 3)). unfold arm_entry.
  eapply ILOOP_intro; try reflexivity.
  - eapply (IMEMg_slots RT AF iframeJ iframe X Σ (mkW s c r) m _ _ XO HS HA HW HWB PR HMEM MU WM); [assumption| |].   (* [N4a] *)
    + intros lo hi [E|[]]. injection E as <- <-. lia.
    + exists j0, j112, j512, j520. unfold iframe_cells, islots; cbv zeta. exact FRM.
  - exact (AM _ MU WM).
Qed.

Lemma dispatch_evt : forall X w Σ ms,
  IHEAD RT X w Σ ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATG X w ->
  evt asegs (fun ms' => exists x11 x12, arm_entry RT X w Σ (arm_pc (is_mode (w_s w))) x11 x12 ms') ms.
Proof.
  intros X [s c r] Σ ms HL XO HS HW HP.
  assert (RM : HEAD <= is_mode s <= MEM) by (destruct HW as (_ & _ & HMF & _); cbn [w_s w_c w_r] in HMF; exact (MF_mode_range _ _ _ _ HMF)).
  assert (NG : ~ (FLAGS <= is_mode s <= HCRC)) by (destruct HP as (_ & _ & _ & _ & H & _); exact H).
  pose proof (put_rangeG X (mkW s c r) HW HP) as PR. cbn [w_r] in PR.
  assert (HWN : is_window_blk s <> None -> ix_hasw X = true) by (destruct HP as (_ & _ & _ & _ & _ & H & _); exact H).
  assert (HWB : is_window_blk s <> None -> is_wbits s = ix_wb X) by (intros _; destruct HP as (_ & H & _); exact H).   (* [N4a] PATG's wbits *)
  destruct HL as (x22 & x5 & x6 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x26 & x23 & F & fc & m & -> & HMEM & HA).
  pose proof HMEM as ((v488 & v504 & j0 & j112 & j512 & j520 & FRM) & _ & _ & _ & [_ ST] & _ & _ & _ & MI & _ & _).
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  ix_open XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  assert (INs : In (il_As (ix_L X), ZI_SIZE) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  unfold PC_DISPATCH, HEAD, MEM, FLAGS, HCRC in *.
  zstep. zstep. if_true.
  zstep. rewrite (sx32_wz (is_mode s)) by lia. zstep. zstep. zstep. zstep.
  replace (wz (is_mode s + 18446744073709535436)) with (wz (is_mode s - 16180))
    by (apply Z_to_bv_eqm; replace (is_mode s + 18446744073709535436) with (is_mode s - 16180 + 1 * 2^64) by lia; rewrite Z_mod_plus_full; reflexivity).
  zstep. br_true.
  zstep. zstep. zstep. zstep.
  destruct (Z_infl_loop.mode_cases _ RM NG) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]];
    rewrite E; unfold HEAD, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM.
  all: zstep; eapply (dispatch_tail X s c r Σ); [exact XO| exact HS| reflexivity| lia| reflexivity| exact HWN| exact HWB| exact PR| exact HMEM| exact HA].   (* [N4a] *)
Qed.

Hypothesis A_HEAD : arm_cpsg RT flush HEAD PC_HEAD (arm_HEAD ivar_ref) 0.
Hypothesis A_DICTID : arm_cpsg RT flush DICTID PC_DICTID (arm_DICTID ivar_ref flush) 0.
Hypothesis A_DICT : arm_cpsg RT flush DICT PC_DICT (arm_DICT ivar_ref flush) 0.
Hypothesis A_TYPE : arm_cpsg RT flush TYPE PC_TYPE (arm_TYPE ivar_ref flush) 0.
Hypothesis A_TYPEDO : arm_cpsg RT flush TYPEDO PC_TYPEDO (arm_TYPEDO ivar_ref flush) 0.
Hypothesis A_STORED : arm_cpsJg RT flush STORED PC_STORED (arm_STORED ivar_ref flush) 0.
Hypothesis A_COPY_ : arm_cpsJg RT flush COPY_ PC_COPY_ arm_COPY_ 0.
Hypothesis A_COPY : arm_cpsJg RT flush COPY PC_COPY arm_COPY 0.
Hypothesis A_TABLE : arm_cpsg RT flush TABLE PC_TABLE (arm_TABLE ivar_ref flush) 0.
Hypothesis A_LENLENS : arm_cpsg RT flush LENLENS PC_LENLENS (arm_LENLENS ivar_ref flush) 0.
Hypothesis A_CODELENS : arm_cpsg RT flush CODELENS PC_CODELENS (arm_CODELENS ivar_ref flush) 0.
Hypothesis A_LEN_ : arm_cpsg RT flush LEN_ PC_LEN_ (arm_LEN_ ivar_ref) 0.
Hypothesis A_LEN : arm_cpsg RT flush LEN PC_LEN (arm_LEN ivar_ref) 0.
Hypothesis A_LENEXT : arm_cpsg RT flush LENEXT PC_LENEXT (arm_LENEXT ivar_ref) 0.
Hypothesis A_DIST : arm_cpsg RT flush DIST PC_DIST (arm_DIST ivar_ref) 0.
Hypothesis A_DISTEXT : arm_cpsg RT flush DISTEXT PC_DISTEXT (arm_DISTEXT ivar_ref) 0.
Hypothesis A_MATCH : arm_cpsg RT flush MATCH PC_MATCH (arm_MATCH ivar_ref) 0.
Hypothesis A_LIT : arm_cpsg RT flush LIT PC_LIT arm_LIT 0.
Hypothesis A_CHECK : arm_cpsg RT flush CHECK PC_CHECK arm_CHECK 0.
Hypothesis A_LENGTH : arm_cpsg RT flush LENGTH PC_LENGTH arm_LENGTH 0.
Hypothesis A_DONE : arm_cpsg RT flush DONE PC_DONE arm_DONE 0.
Hypothesis A_BAD : arm_cpsg RT flush BAD PC_BAD arm_BAD 0.
Hypothesis A_MEM : arm_cpsg RT flush MEM PC_MEM arm_MEM 0.

Lemma arm_any : forall X w Σ PMc x11 x12 ms,
  vmgrow_stable PMc -> mat_stable PMc -> ix_flush X = flush ->
  arm_entry RT X w Σ (arm_pc (is_mode (w_s w))) x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w ->
  0 <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' (0)
               /\ ASTA RT Σ' PMc (fun ms' => IPOSTJ RT X Σ' (dispatch ivar_ref flush w) ms' /\ PATG X (wof (dispatch ivar_ref flush w))) cf).
Proof.
  intros X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HC.
  assert (RM : HEAD <= is_mode (w_s w) <= MEM).
  { destruct w as [s c r]. destruct HW as (_ & _ & HMF & _). cbn [w_s w_c w_r] in *. exact (MF_mode_range _ _ _ _ HMF). }
  assert (NG : ~ (FLAGS <= is_mode (w_s w) <= HCRC)) by (destruct HP as (_ & _ & _ & _ & H & _); exact H).
  Local Ltac use_arm HARM HDISP E HL HC := rewrite (HDISP _ E); rewrite E in HL; first [eapply HARM | eapply (arm_cpsJg_of_cpsg RT _ _ _ _ _ HARM)]; try eassumption.
  destruct (Z_infl_loop.mode_cases _ RM NG) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]].
  - use_arm A_HEAD (Z_infl_loop.disp_HEAD flush) E HL HC.
  - use_arm A_DICTID (Z_infl_loop.disp_DICTID flush) E HL HC.
  - use_arm A_DICT (Z_infl_loop.disp_DICT flush) E HL HC.
  - use_arm A_TYPE (Z_infl_loop.disp_TYPE flush) E HL HC.
  - use_arm A_TYPEDO (Z_infl_loop.disp_TYPEDO flush) E HL HC.
  - use_arm A_STORED (Z_infl_loop.disp_STORED flush) E HL HC.
  - use_arm A_COPY_ (Z_infl_loop.disp_COPY_ flush) E HL HC.
  - use_arm A_COPY (Z_infl_loop.disp_COPY flush) E HL HC.
  - use_arm A_TABLE (Z_infl_loop.disp_TABLE flush) E HL HC.
  - use_arm A_LENLENS (Z_infl_loop.disp_LENLENS flush) E HL HC.
  - use_arm A_CODELENS (Z_infl_loop.disp_CODELENS flush) E HL HC.
  - use_arm A_LEN_ (Z_infl_loop.disp_LEN_ flush) E HL HC.
  - use_arm A_LEN (Z_infl_loop.disp_LEN flush) E HL HC.
  - use_arm A_LENEXT (Z_infl_loop.disp_LENEXT flush) E HL HC.
  - use_arm A_DIST (Z_infl_loop.disp_DIST flush) E HL HC.
  - use_arm A_DISTEXT (Z_infl_loop.disp_DISTEXT flush) E HL HC.
  - use_arm A_MATCH (Z_infl_loop.disp_MATCH flush) E HL HC.
  - use_arm A_LIT (Z_infl_loop.disp_LIT flush) E HL HC.
  - use_arm A_CHECK (Z_infl_loop.disp_CHECK flush) E HL HC.
  - use_arm A_LENGTH (Z_infl_loop.disp_LENGTH flush) E HL HC.
  - use_arm A_DONE (Z_infl_loop.disp_DONE flush) E HL HC.
  - use_arm A_BAD (Z_infl_loop.disp_BAD flush) E HL HC.
  - use_arm A_MEM (Z_infl_loop.disp_MEM flush) E HL HC.
Qed.

Definition LPOSTA (X : ictx) (Σ : rts RT) (res : istop * iw) : machine_state -> Prop :=
  fun ms => (match fst res with SLeave => ILEAVE RT X (snd res) Σ ms | SRet rc => IRET RT X rc (snd res) Σ ms end)
            /\ WINV (snd res) /\ ATY (w_s (snd res)) /\ PATG X (snd res).

Lemma inf_loopA_n : forall (k : nat) n X w Σ PMc ms, Z.to_nat n = k ->
  vmgrow_stable PMc -> mat_stable PMc -> ix_flush X = flush ->
  IHEAD RT X w Σ ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> PHI w < n ->
  0 <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' (0)
               /\ ASTA RT Σ' PMc (LPOSTA X Σ' (iterZ n (Z_infl_loop.lstep flush) (fun w => (SLeave, w)) w)) cf).
Proof.
  induction k as [|k IH]; intros n X w Σ PMc ms Ek FDO MST EF HL XO HS HW HT HP HPHI HCR.
  - exfalso. pose proof (PHI_nonneg w HW). lia.
  - rewrite iterZ_step by lia.
    pose proof (acost_range (is_mode (w_s w))) as AR. pose proof (lcost_nonneg flush k) as LN.
    intros T cf Hcf Hk.
    pose proof (dispatch_evt X w Σ ms HL XO HS HW HP) as W.
    apply (cps_realizes asegs _ _ T cf (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : ms = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hcf).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (x11 & x12 & HE) & Hc1'). clear Hc1.
    assert (HC1 : 0 <= rt_credit RT Σ).
    { destruct (dispatch ivar_ref flush w); [pose proof (LN w0); lia| lia| lia]. }
    apply (arm_any X w Σ PMc x11 x12 ms1 FDO MST EF HE XO HS HW HT HP HC1 T cf1 Hc1').
    intros cf2 (Σ2 & SAME & Hc2).
    destruct w as [s c r].
    pose proof (dispatch_safe flush (mkW s c r) s c r HW (Z.le_refl _)) as HSAFE.
    pose proof (dispatch_aty ivar_ref flush (mkW s c r) HT) as HT'.
    unfold Z_infl_loop.lstep in *.
    destruct (dispatch ivar_ref flush (mkW s c r)) as [[] w'| w'| rc w'] eqn:ED; cbn [POST ATYr wof IPOSTJ fst snd] in *.
    + destruct HSAFE as [HW' HLT].
      destruct (ASTA_unpack RT Σ2 _ _ cf2 Hc2) as (ms2 & (HL' & HPAT) & Hc2'). clear Hc2.
      pose proof (IΣ_same RT X Σ Σ2 _ HS SAME) as HS2. pose proof SAME as (_ & _ & _ & CR2).
      apply (IH (n - 1) X w' Σ2 PMc ms2 ltac:(lia) FDO MST EF HL' XO HS2 HW' HT' HPAT ltac:(lia) ltac:(lia) T cf2 Hc2').
      intros cf3 (Σ3 & SAME3 & Hc3). apply Hk. exists Σ3. split; [exact (za_same_trans RT _ _ _ _ _ SAME SAME3)| exact Hc3].
    + apply Hk. exists Σ2. split; [eapply za_same_le; [exact SAME| lia]|].
      apply (ASTA_conseq RT Σ2 _ _ _ cf2 Hc2). intros ms' (HPOST & HPAT). unfold LPOSTA. cbn [fst snd].
      split; [exact HPOST|]. split; [exact HSAFE|]. split; [exact HT'| exact HPAT].
    + destruct HSAFE as [HW' _]. apply Hk. exists Σ2. split; [eapply za_same_le; [exact SAME| lia]|].
      apply (ASTA_conseq RT Σ2 _ _ _ cf2 Hc2). intros ms' (HPOST & HPAT). unfold LPOSTA. cbn [fst snd].
      split; [exact HPOST|]. split; [exact HW'|]. split; [exact HT'| exact HPAT].
Qed.

Theorem inf_loopA_spec : forall X w Σ PMc ms,
  vmgrow_stable PMc -> mat_stable PMc -> ix_flush X = flush ->
  IHEAD RT X w Σ ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w ->
  PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
  0 <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' (0)
               /\ ASTA RT Σ' PMc (LPOSTA X Σ' (inf_loop ivar_ref flush w)) cf).
Proof.
  intros X w Σ PMc ms FDO MST EF HL XO HS HW HT HP HPHI HCR. unfold inf_loop.
  exact (inf_loopA_n _ _ X w Σ PMc ms eq_refl FDO MST EF HL XO HS HW HT HP HPHI HCR).
Qed.
End Loop.
