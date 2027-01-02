(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_codelens1A.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_codelens1A.v, source md5
  , mover md5                                  *)
(* reloc-w5rta f6a9ecc132bba670cb9be78f637084e2 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_a_dist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.P.Z_infl_a_lenlens1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_c_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ItableModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_TABLE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENLENS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_CODELENS1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_CODELENS11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeA5.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_matchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_tableA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenlens1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenlensA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_len1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_codelens1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_c_kitA.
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
Import Z_infl_c_pure Z_infl_c_tab.
Local Notation pullr := RefInflateArmLib.pullr.
Import Zg_infl_c_kit.

(* [A14] g-residue 11-11: the NEEDBITS loop heads read off the 1.4 code (the link map had rotated 16 / 17 / 18) *)
Definition PC_CL_L1 : Z := 0xa08dc.
Definition PC_CL_H16 : Z := 0xa0a74.
Definition PC_CL_H17 : Z := 0xa0a08.
Definition PC_CL_H18 : Z := 0xa0ad8.

(* [A14] the IMEMc close whose next pin is Some nx while the frame's next slot spells it another way (next + 1 after a pull):
   the frame witness takes the pin itself *)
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
(* sp_sep: a first attempt for the kit's separation solver islia (the side conditions of the group transports):
   the output / input apart facts are taken once, only the layout facts are kept, each part of the goal is solved
   apart. Every alternative of the kit's definition still follows. *)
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
Ltac ma_close_imemcS RT AF m c :=
  lazymatch goal with |- IMEMc ?nl (Some ?nx) ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA (IMEMc_intro nl (Some nx))
    ltac:(idtac; lazymatch goal with |- iframeC _ _ _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ =>
          exists (irset_next r' nx); do 3 eexists;
          split; [cbn [next_pin]; ired; repeat split; first [reflexivity| assumption| congruence| lia] | unfold islotsC; cbv zeta; ired; close_cells FRM] end end)
  end end.

(* [A14] the 16 loop forgets the frame's next (1.4 keeps next in t4 there and leaves +496 stale) *)
Lemma IMEMc_forget {ALLOC : allocator} : forall nl o X w (m : mem), IMEMc nl o X w m -> IMEMc nl None X w m.
Proof.
  intros nl o X w m H. unfold IMEMc, IMEMg in *. destruct H as (HF & HR). split; [| exact HR].
  destruct HF as (r0 & j0 & j512 & j520 & (E & _) & HF). exists r0, j0, j512, j520. split; [split; [exact E| exact I]| exact HF].
Qed.

Section A_CL1G.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition DECGc (nl : Z) (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (rb : iregs) (RES : ares Z) (rf : iregs) (p : codeptr) (index need : Z -> Z)
    (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ rf = r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ REGS c r1 /\ pulled rb r1
                  /\ ILOOPc RT nl (Some (ir_next r1)) X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ pulled rb r1 /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition NBGc (nl : Z) (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPc RT nl (Some (ir_next r1)) X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').

Lemma clG_entry : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CODELENS q ms -> CLE X r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  0 <= is_have s <= 320 -> 257 <= is_nlen s <= 286 -> 1 <= is_ndist s <= 30 -> 0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists q',
     if is_have s <? is_nlen s + is_ndist s
     then ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_B q' ms' /\ CLB X s r (is_have s) q'
     else ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_X q' ms' /\ CLX X s r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP RH RNL RND RN CPO RPUT.
  unfold CLE in HQ. hred_in HQ. destruct HQ as (E1 & E10 & E30 & E19 & E27 & E20 & E29 & E26 & E31).
  subst. destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof (ones_range15 (is_lenbits s) RN) as RMK.
  zhide. unfold PC_CODELENS.

  zs. zs. zs. zs. zs. zs. if_true.

  zs. zs. zs. zs. zs. zs. if_true.

  zs. zs. zs. zs. zs. zs. if_true.

  zs. zs. zs. zs.
  zs. br_cases K.
  -
    replace (is_have s <? is_nlen s + is_ndist s) with false by (symmetry; apply Z.ltb_ge; lia).
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLX. hred. repeat split; try reflexivity; ireg. }
    ma_close_imemc RT AF m c.
  - replace (is_have s <? is_nlen s + is_ndist s) with true by (symmetry; apply Z.ltb_lt; lia).

    zs. zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs. rewrite clang_mask32 by lia. zs. zs.
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLB, CLK. hred. repeat split; try reflexivity; ireg. }
    ma_close_imemc RT AF m c.
Qed.

(* [A14] g-residue 11-11: the 1.4 pull loop (L1         ..        ), read off the code: the entry regs r0 stay in
   t2 (have), t3 (next) and s3 (bits) for the leave stub (        recomputes bits / next from them); the current r in
   s11 (have), a1 (next), t1 and t5 (bits; t5 is the shift), s4 (hold); t4 / a3 the index and its bits; next is also
   stored back into +496 after every pull (       ); t6 is reloaded each step; t5 is not the home here *)
Definition cl_L1 (X : ictx) (s : inflate_state) (r0 r : iregs) (q : iscrh) : Prop :=
  let i := dec_idx1 (is_lenbits s) (ir_hold r) in
  h5 q = wz (Z.ones (is_lenbits s)) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h15 q = wz (is_nlen s + is_ndist s)
  /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB) /\ h26 q = wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB)
  /\ h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h31 q = wz (il_As (ix_L X) + 108)
  /\ h17 q = wz (is_have s) /\ h7 q = wz (ir_have r0) /\ h19 q = wz (ir_bits r0) /\ h28 q = wz (il_NI (ix_L X) + ir_next r0)
  /\ h27 q = wz (ir_have r) /\ h11 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h6 q = wz (ir_bits r) /\ h30 q = wz (ir_bits r) /\ h20 q = wz (ir_hold r)
  /\ h29 q = wz i /\ h13 q = wz (code_bits (code_at s (is_lencode s) i))
  /\ h12 q = wz (is_nlen s).

Lemma clG_loop1 : forall k X s c r0 r rf Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_L1 q ms -> cl_L1 X s r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_bits r0 -> 0 <= ir_have r0 < 2^31 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  (* [A14] the window facts of PATG (r-free), for carrying the window group across the 1.4 frame store *)
  is_wbits s = ix_wb X -> (is_window_blk s <> None -> ix_hasw X = true) ->
  arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) ->
  0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  ir_bits r < code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r))) ->
  dchk k c (dec_idx1 (is_lenbits s)) code_bits (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r = Some rf ->
  evt asegs (DECGc (is_nlen s) X Σ s c r0 (DECODE_k k (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits (mkW s c r)) rf
               (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits PC_CL_J (cl_QJ X s r0)) ms.
Proof.
  induction k as [|k IH]; intros X s c r0 r rf Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS HPL HB0 HH0 Pin Pin1 PWB PWIN POUT RN CPO HB HD.
  { exfalso. exact (CK_short0 _ _ _ _ _ _ _ HD HB). }
  unfold cl_L1 in HQ. hred_in HQ.
  destruct HQ as (E5 & E16 & E15 & E14 & E26 & E1 & E10 & E31 & E17 & E7 & E19 & E28 & E27 & E11 & E6 & E30 & E20 & E29 & E13 & E12).
  subst x5 x16 x15 x14 x26 x1 x10 x31 x17 x7 x19 x28 x27 x11 x6 x30 x20 x29 x13 x12.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. cbn [w_s w_c w_r] in *.
  (* [A14] 1.4 stores next back into +496 after every pull, so the frame is closed from the new memory *)
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  (* [A14] the output bytes opened (with their length) so the frame store carries them, as in lenlens1A *)
  unfold iout in OUT. pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL) as (CU1 & CU2 & CU3 & CU4 & CU5).
  destruct (Zg_infl_defs.pulled_eqs r0 r HPL) as (EQ1 & EQ2 & EQ3 & EQ4 & EQ5).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *.
  pose proof (ones_range15 n RN) as RMK.
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI0 RN0].
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p (dec_idx1 n (ir_hold r)) CPO RI0 ltac:(lia)) as CPR.
  pose proof (dec_idx1_range n (ir_hold r) ltac:(lia) RN) as RI0r.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_CL_L1.
  zs. br_cases K.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (DC_dry k p (dec_idx1 n) code_bits s c r) by lia.
      pose proof (CK_dry _ _ _ _ _ _ _ _ HD HB H0) as ->.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      rewrite (Zg_infl_defs.zx32_small (ir_have r0)) by lia. rewrite Z.shiftl_mul_pow2 by lia.
      apply evt_done. right. exists r. split; [reflexivity|]. split; [exact HPL|].
      eapply ILEAVE_intro; ired; [first [ireg| f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia] .. | eapply IMEML_of_IMEMc; [exact HMEM| reflexivity..]| exact HA]. }

  pose proof (CK_pull _ _ _ _ _ _ _ _ HD HB ltac:(lia)) as HD'.
  rewrite (DC_pull k p (dec_idx1 n) code_bits s c r) by lia.
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r0 r HREGS HB0 HPL ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E22' & E2 & E5' & E6' & E3 & E4 & E1' & E8 & E9 & RH1).
  pose proof (hold64_of_pull _ _ RH1 ltac:(lia)) as RH1'.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in RH1.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y13 y29 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 y29 x30 x31) F (wz PC_CL_P1) fc rv mm ro)) end).
  { intros y13 y29. unfold PC_CL_P1. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    (* [A14] IN folded back before the frame store, so the store keeps it for the close (which carries it across the munch) *)
    zs. zs. clear RD. fold (iin m X) in IN. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    replace (arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r + ir_hold r) with (ir_hold (pullr c r)) by lia.
    pose proof (dec_idx1_land n (ir_hold (pullr c r)) ltac:(lia) RN) as EI1. pose proof (dec_idx1_range n (ir_hold (pullr c r)) ltac:(lia) RN) as RI1'.
    set (h22 := ir_hold (pullr c r)) in *.
    zs. rewrite EI1. set (i1 := dec_idx1 n h22) in *. set (e1 := code_at s p i1) in *. pose proof (code_bits_range e1) as RB1.
    destruct (CK_range _ _ _ _ _ _ _ _ HD') as [RI1 RN1]. fold h22 i1 e1 in RI1, RN1.
    pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i1 CPO RI1 ltac:(lia)) as CPR1.
    zs. rewrite (Z.shiftl_mul_pow2 i1 2) by lia. change (2^2) with 4. zs. zs.
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i1 1 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p +
      i1 * 4 + 1) HA IN' ltac:(lia) CPO RI1 ltac:(lia) ltac:(lia)) as RD.
    zs. zs. zs. clear RD. zs. if_false.
    (* [A14] 1.4: add s7,1; sd s7,496(s1) (next back into the frame), then the bits read *)
    zs. zs.
    (* [A14] the codes group, carried across the frame store *)
    lazymatch goal with MUs : munch ?W m ?m1 |- _ =>
      pose proof Gc as Gc1;
      pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]; pose proof (xo_laysep _ XO) as XSEP;
      apply (icodes_munch asegs m m1 (ix_L X) s W) in Gc1; [| exact MUs| cbn [disjoint_from]; slia]; clear SEPNI SEPNO XSEP end.
    pose proof (code_rd_bitsA (ALLOC := ALLOC) _ (ix_L X) s p i1 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i1 *
      4 + 1)) MI Gc1 CPO RI1 ltac:(f_equal; lia)) as RD.
    fold e1 in RD. zs. cbv beta. rewrite (bv8_small (code_bits e1)) by lia. clear RD.
    zs. zs. zs. zs. zs.
    zs. br_cases K3.
    *
      assert (K3' : ir_bits (pullr c r) < code_bits (code_at s p (dec_idx1 n (ir_hold (pullr c r))))) by (fold h22; fold i1; fold e1; rewrite E6'; lia).
      eapply (IH X s c r0 (pullr c r) rf Σ);
        [ eapply ILOOPc_intro; try reflexivity; [unfold pullr; ired; ma_close_imemcS RT AF m c| exact (AM _ MU WM)]
        | unfold cl_L1; hred; fold p n; fold h22; fold i1; fold e1; rewrite E22', E2, E6'; repeat split; ireg
        | exact XO | exact HS | exact HREGS1 | exact HPL1 | exact HB0 | exact HH0 | exact Pin | exact Pin1 | exact PWB | exact PWIN | exact POUT | exact RN | exact CPO | exact K3' | exact HD' ].
    *
      assert (K3' : code_bits (code_at s p (dec_idx1 n (ir_hold (pullr c r)))) <= ir_bits (pullr c r)) by (fold h22; fold i1; fold e1; rewrite E6'; lia).
      rewrite (DC_found k p (dec_idx1 n) code_bits s c (pullr c r)) by exact K3'.
      destruct (CK_found _ _ _ _ _ _ _ _ HD' K3') as [_ ->].
      (* [A14] 1.4:          , then ld t5,448(s1) (the home back) before J *)
      zs. zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split; [reflexivity|]. split; [exact K3'|]. split; [exact RI1|].
      split; [exact HREGS1|]. split; [exact HPL1|]. split.
      -- eapply ILOOPc_intro; try reflexivity; [unfold pullr; ired; ma_close_imemcS RT AF m c| exact (AM _ MU WM)].
      -- unfold cl_QJ, CLK. hred. fold p n. fold h22. fold i1. fold e1. rewrite ?E22', ?E2, ?E6'. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma clG_dec : forall X s c r rf Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_B q ms -> CLB X s r (is_have s) q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) ->
  0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  dchk 8 c (dec_idx1 (is_lenbits s)) code_bits (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r = Some rf ->
  evt asegs (DECGc (is_nlen s) X Σ s c r (DECODE_k 8 (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits (mkW s c r)) rf
               (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits PC_CL_J (cl_QJ X s r)) ms.
Proof.
  intros X s c r rf Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP RN CPO HD.
  unfold CLB, CLK in HQ. hred_in HQ.
  destruct HQ as ((E5 & E16 & E15 & E14 & E26 & E1 & E10 & E30 & E31 & E12) & E17 & E28 & E7 & E19 & E20 & E27).
  subst x5 x16 x15 x14 x26 x1 x10 x30 x31 x12 x17 x28 x7 x19 x20 x27.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & _).
  (* [A14] the window facts of PATG, for carrying the window group across the frame store *)
  assert (PWB : is_wbits s = ix_wb X) by exact (Zg_infl_defs.PATG_wb _ _ HP).
  assert (PWIN : is_window_blk s <> None -> ix_hasw X = true) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HP)))))).
  pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  apply (id : _ -> hide _) in RH.
  (* [A14] 1.4 stores next into +496 at B (both exits): the frame is closed from the new memory *)
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold iout in OUT. pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *.
  pose proof (dec_idx1_land n (ir_hold r) ltac:(lia) RN) as EI0. pose proof (dec_idx1_range n (ir_hold r) ltac:(lia) RN) as RI0'.
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI0 RN0]. pose proof (ones_range15 n RN) as RMK.
  zhide.
  unfold PC_CL_B.

  zs. rewrite EI0.
  set (i0 := dec_idx1 n (ir_hold r)) in *. set (e0 := code_at s p i0) in *.
  pose proof (code_bits_range e0) as RB0. pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i0 CPO RI0 ltac:(lia)) as
    CPR.
  zs. rewrite (Z.shiftl_mul_pow2 i0 2) by lia. change (2^2) with 4. zs. zs.
  pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i0 1 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i0
    * 4 + 1) HA IN' ltac:(lia) CPO RI0 ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD. zs. if_false.
  pose proof (code_rd_bitsA (ALLOC := ALLOC) m (ix_L X) s p i0 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i0 * 4
    + 1)) MI Gc CPO RI0 ltac:(f_equal; lia)) as RD.
  fold e0 in RD. zs. cbv beta. rewrite (bv8_small (code_bits e0)) by lia. clear RD.
  zs. br_cases K.
  -
    rewrite (DC_found 8 p (dec_idx1 n) code_bits s c r) by (fold i0; fold e0; lia).
    destruct (CK_found _ _ _ _ _ _ _ _ HD ltac:(fold i0; fold e0; lia)) as [_ ->].
    (* [A14] 1.4 found exit (       ): sd t3,496(s1); mv s11,t2; mv t1,s3; j J *)
    zs. zs. zs. zs.
    apply evt_done. left. eexists r, _. split; [reflexivity|]. split; [reflexivity|]. split; [fold i0; fold e0; lia|]. split; [exact RI0|].
    split; [exact HREGS|]. split; [unfold hide in RH; exact (pulled_refl r Rh (conj RB RH))|].
    split; [eapply ILOOPc_intro; try reflexivity; [ma_close_imemcS RT AF m c| exact (AM _ MU WM)]|].
    unfold cl_QJ, CLK. hred. fold p. fold n. fold i0. fold e0. repeat split; try reflexivity; ireg.
  - assert (K' : ir_bits r < code_bits (code_at s p (dec_idx1 n (ir_hold r)))) by (fold i0; fold e0; exact K).
    (* [A14] 1.4 (       ): mv a1,t3; mv t1,s3; mv t5,s3; mv s11,t2; sd t3,496(s1); then L1 *)
    zs. zs. zs. zs. zs. unfold hide in RH.
    eapply (clG_loop1 8%nat X s c r r rf Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPc_intro; try reflexivity; [ma_close_imemcS RT AF m c| exact (AM _ MU WM)]
      | unfold cl_L1; hred; fold p n; fold i0; fold e0; repeat split; try reflexivity; ireg
      | exact XO | exact HS | exact HREGS | apply pulled_refl; [exact Rh| exact (conj RB RH)] | lia | lia | exact Pin | exact Pin1
      | exact PWB | exact PWIN | exact Pout | exact RN | exact CPO
      | exact K' | exact HD ].
Qed.
Lemma clG_lit : forall X s c r r1 Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r1)) X (mkW s c r) Σ PC_CL_V q ms -> cl_QV X s r r1 q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  ir_in r1 = ir_in r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_put r1 = ir_put r -> ir_left r1 = ir_left r ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= ir_bits r1 <= 63 -> 0 <= ir_hold r1 < 2^64 ->
  code_val (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) < 16 ->
  arr_len (is_lens s) = 320 -> 0 <= is_have s < is_nlen s + is_ndist s -> 257 <= is_nlen s <= 286 -> 1 <= is_ndist s <= 30 ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) -> 0 <= ir_have r1 < 2^32 -> 0 <= ir_next r1 ->
  let here := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  let s' := cl_lit s (code_val here) in let r' := ddrop r1 (code_bits here) in
  evt asegs (fun ms' => exists q',
     if is_have s + 1 <? is_nlen s + is_ndist s
     then ILOOPc RT (is_nlen s) (Some (ir_next r')) X (mkW s' c r') Σ PC_CL_B q' ms' /\ CLB X s' r' (is_have s + 1) q'
     else ILOOPc RT (is_nlen s) (Some (ir_next r')) X (mkW s' c r') Σ PC_CL_X q' ms' /\ CLX X s' r' q') ms.
Proof.
  intros X s c r r1 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP
         EI EO ER EP EL RB1 RH1 V LL RHV RNL RND RPUT RHV1 RN1.
  unfold cl_QV, CLK in HQ. hred_in HQ.
  destruct HQ as (E7 & E13 & E6 & E27 & E20 & E17 & (E5 & E16 & E15 & E14 & E26 & E1 & E10 & E30 & E31 & E12)). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ll_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ll_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ll_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_llW RT X Σ XO HS)]. }
  unfold ll_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold ilens, u16arr in Gl. pose proof (av16_zlength (is_lens s) 320 ltac:(lia)) as L16.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *. set (i := dec_idx1 n (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI.
  assert (EV : wrap16 (code_val e) = code_val e) by (apply wrap16_id; lia).
  zhide. unfold PC_CL_V.

  zs. zs. if_false. zs. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.

  zs. rewrite (shl32_shr31' (is_have s)) by lia.
  zs. zs. zs. zs. zs.
  zs. if_false.

  zs. rewrite (land63_small (code_bits e)) by lia. zs.
  st16 Gl (is_lens s) 320 (il_As (ix_L X) + 168) (is_have s) (wrap16 (code_val e)) ltac:(rewrite EV; reflexivity).
  clear XOS XSEP.
  assert (ARR' : iarrs (cl_lit s (code_val e))) by (unfold iarrs in *; unfold cl_lit; ired; rewrite ?arr_len_set; exact ARR).
  clear ARR. rename ARR' into ARR.

  zs. zs. zs. zs.
  zs. br_cases K.
  - replace (is_have s + 1 <? is_nlen s + is_ndist s) with true by (symmetry; apply Z.ltb_lt; lia).
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLB, CLK, cl_lit, ddrop. hred. ired. fold p n i e. rewrite (wrap32_id (ir_bits r1 - code_bits e)) by lia. repeat split; try reflexivity; ireg. }
    unfold cl_lit; ired. unfold iset_have; ired. unfold iset_lens; ired. unfold ddrop; ired. fold p n i e. rewrite <- EP in OUT.
    ma_close_imemc RT AF m c.
  - replace (is_have s + 1 <? is_nlen s + is_ndist s) with false by (symmetry; apply Z.ltb_ge; lia).
    zs. apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLX, ddrop. hred. ired. fold p n i e. rewrite (wrap32_id (ir_bits r1 - code_bits e)) by lia. repeat split; try reflexivity; ireg. }
    unfold cl_lit; ired. unfold iset_have; ired. unfold iset_lens; ired. unfold ddrop; ired. fold p n i e. rewrite <- EP in OUT.
    ma_close_imemc RT AF m c.
Qed.

(* [A14] g-residue 11-11: the 1.4 NEEDBITS loops, read off lnk14-inflate.dis.
   H16 (       ): next in t4 and a1, bits in t1 and t3, need in t2, t5 = shadow(st+8) at the head; the frame's +496 is stale (None).
   H17 / H18 (        /        ): next in a1 and in the frame's +496 (stored after every pull), bits in t1 and t3, need in t2,
   t4 / t5 temps, t6 = st+108. *)
Definition cl_NL16 (X : ictx) (s : inflate_state) (r0 r1 r : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h5 q = wz (Z.ones (is_lenbits s)) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h15 q = wz (is_nlen s + is_ndist s)
  /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB) /\ h26 q = wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB)
  /\ h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h13 q = wz (code_bits e) /\ h17 q = wz (is_have s) /\ h7 q = wz (code_bits e + 2)
  /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h6 q = wz (ir_bits r) /\ h28 q = wz (ir_bits r)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h29 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h12 q = wz (is_nlen s).

Lemma clG_nloop16 : forall f X s c r0 r1 r Σ q ms,
  ILOOPc RT (is_nlen s) None X (mkW s c r) Σ PC_CL_H16 q ms -> cl_NL16 X s r0 r1 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> ir_left r = ir_left r0 -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  is_wbits s = ix_wb X -> (is_window_blk s <> None -> ix_hasw X = true) -> arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) ->
  code_val (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) = 16 ->
  0 <= code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= 32 ->
  ir_bits r < code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 2 ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 2 <= ir_bits r + 8 * Z.of_nat f ->
  evt asegs (NBGc (is_nlen s) X Σ s c (NEEDBITS_k f (code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 2) (mkW s c r))
               PC_CL_N16 (cl_QN X s r0 r1)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r1 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS EL Pin Pin1 PWB PWIN POUT EV RCB HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  unfold cl_NL16 in HQ. hred_in HQ.
  destruct HQ as (E5 & E16' & E15 & E14 & E26 & E1 & E10 & E30 & E13 & E17 & E7 & E27 & E20 & E6 & E28 & E11 & E29 & E12).
  subst x5 x16 x15 x14 x26 x1 x10 x30 x13 x17 x7 x27 x20 x6 x28 x11 x29 x12.
  destruct HL as (m & -> & HMEM & HA). hred.
  set (e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) in *.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & _) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  (* [A14] the 16 exit stores the pulled next into +496 (sd t6,496 at        ): the frame is closed from the new memory there *)
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold iout in OUT. pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_CL_H16.
  zs. br_cases K.
  2:{
      (* [A14] 1.4:          ; mv s10,t4; mv s3,t1; ld s7,288; ld t4,112; ld t3,456; ld a1,360; lbu a1; beqz -> LEAVE *)
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f (code_bits e + 2) s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      apply evt_done. right. exists r. split; [reflexivity|].
      eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMc; [exact HMEM| reflexivity..]| exact HA]. }
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E22' & E2 & E5' & E6' & E3 & E4 & E1' & E8 & E9 & RH1).
  apply (id : _ -> hide _) in RH.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  (* [A14] 1.4 H16 head: srl t5,a1,3; add t5,t5,s5; lb t5; bnez t5 (slow: and t6,a1,7; blt t6,t5) *)
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y30 y31 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 y30 y31) F (wz PC_CL_P16) fc rv mm ro)) end).
  { intros y30 y31. unfold PC_CL_P16. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    (* [A14] 1.4 P16: lbu t5,0(t4); add t6,t4,1; add t1,8; add a1,1; sll t4,t5,t3; add t3,8; add s4,t4,s4; addw s11,-1; mv t4,t6;
       ld t5,448; bltu t3,t2 *)
    zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia. zs. zs. zs.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 2) s c r) by lia.
      eapply (IH X s c r0 r1 (pullr c r) Σ);
        [ eapply ILOOPc_intro; try reflexivity; [eapply IMEMc_regs; [exact HMEM| first [assumption| symmetry; assumption]..]| exact HA]
        | unfold cl_NL16; hred; fold e; rewrite E22', E2, E5', E6'; repeat split; ireg
        | exact XO | exact HS | exact HREGS1 | rewrite E4; exact EL | exact Pin | exact Pin1 | exact PWB | exact PWIN | exact POUT | exact EV
        | fold e; exact RCB | fold e; rewrite E6'; lia | fold e; rewrite E6'; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 2) s c r) by lia. rewrite (Zg_infl_defs.NB_done f (code_bits e + 2) s c (pullr c r)) by (rewrite E6'; lia).
      (* [A14] 1.4:          ; sd t6,496(s1); then N16 *)
      zs. zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPc_intro; try reflexivity; [unfold pullr; ired; ma_close_imemcS RT AF m c| exact (AM _ MU WM)].
      -- unfold cl_QN; hred. fold e. rewrite EV, E22', E2, E5', E6'. cbn [Z.eqb Pos.eqb].
         repeat split; try reflexivity; try ireg; try (left; reflexivity); try (right; ireg). }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Definition cl_NL17 (X : ictx) (s : inflate_state) (r0 r1 r : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h5 q = wz (Z.ones (is_lenbits s)) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h15 q = wz (is_nlen s + is_ndist s)
  /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB) /\ h26 q = wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB)
  /\ h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108)
  /\ h13 q = wz (code_bits e) /\ h17 q = wz (is_have s) /\ h7 q = wz (code_bits e + 3)
  /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h6 q = wz (ir_bits r) /\ h28 q = wz (ir_bits r)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h12 q = wz (is_nlen s).

Lemma clG_nloop17 : forall f X s c r0 r1 r Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_H17 q ms -> cl_NL17 X s r0 r1 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> ir_left r = ir_left r0 -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  is_wbits s = ix_wb X -> (is_window_blk s <> None -> ix_hasw X = true) -> arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) ->
  code_val (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) = 17 ->
  0 <= code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= 32 ->
  ir_bits r < code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 3 ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 3 <= ir_bits r + 8 * Z.of_nat f ->
  evt asegs (NBGc (is_nlen s) X Σ s c (NEEDBITS_k f (code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 3) (mkW s c r))
               PC_CL_N17 (cl_QN X s r0 r1)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r1 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS EL Pin Pin1 PWB PWIN POUT EV RCB HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  unfold cl_NL17 in HQ. hred_in HQ.
  destruct HQ as (E5 & E16' & E15 & E14 & E26 & E1 & E10 & E30 & E31 & E13 & E17 & E7 & E27 & E20 & E6 & E28 & E11 & E12).
  subst x5 x16 x15 x14 x26 x1 x10 x30 x31 x13 x17 x7 x27 x20 x6 x28 x11 x12.
  destruct HL as (m & -> & HMEM & HA). hred.
  set (e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) in *.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  (* [A14] 1.4 stores next into +496 after every pull (sd t4,496 at        ) *)
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold iout in OUT. pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_CL_H17.
  zs. br_cases K.
  2:{
      (* [A14] 1.4:          ; mv s3,t1; ld s7,288; ld t4,112; ld t3,456; ld s10,496; ld a1,360; lbu a1; beqz -> LEAVE *)
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f (code_bits e + 3) s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      apply evt_done. right. exists r. split; [reflexivity|].
      eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMc; [exact HMEM| reflexivity..]| exact HA]. }
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E22' & E2 & E5' & E6' & E3 & E4 & E1' & E8 & E9 & RH1).
  apply (id : _ -> hide _) in RH.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  (* [A14] 1.4 H17 head: srl t4,a1,3; add t4,t4,s5; lb t4; bnez t4 (slow: and t5,a1,7; blt t5,t4) *)
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y29 y30 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 y29 y30 x31) F (wz PC_CL_P17) fc rv mm ro)) end).
  { intros y29 y30. unfold PC_CL_P17. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    (* [A14] 1.4 P17: ld t4,496; lbu t5,0(t4); add t4,1; add t1,8; add a1,1; sll t5,t5,t3; add t3,8; add s4,t5,s4; addw s11,-1;
       sd t4,496; ld t5,448; bltu t3,t2 *)
    zs. zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia. zs. zs. zs.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 3) s c r) by lia.
      eapply (IH X s c r0 r1 (pullr c r) Σ);
        [ eapply ILOOPc_intro; try reflexivity; [unfold pullr; ired; ma_close_imemcS RT AF m c| exact (AM _ MU WM)]
        | unfold cl_NL17; hred; fold e; rewrite E22', E2, E5', E6'; repeat split; ireg
        | exact XO | exact HS | exact HREGS1 | rewrite E4; exact EL | exact Pin | exact Pin1 | exact PWB | exact PWIN | exact POUT | exact EV
        | fold e; exact RCB | fold e; rewrite E6'; lia | fold e; rewrite E6'; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 3) s c r) by lia. rewrite (Zg_infl_defs.NB_done f (code_bits e + 3) s c (pullr c r)) by (rewrite E6'; lia).
      (* [A14] 1.4:           (N17) *)
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPc_intro; try reflexivity; [unfold pullr; ired; ma_close_imemcS RT AF m c| exact (AM _ MU WM)].
      -- unfold cl_QN; hred. fold e. rewrite EV, E22', E2, E5', E6'. cbn [Z.eqb Pos.eqb].
         repeat split; try reflexivity; try ireg; try (left; reflexivity); try (right; ireg). }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Definition cl_NL18 (X : ictx) (s : inflate_state) (r0 r1 r : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h5 q = wz (Z.ones (is_lenbits s)) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h15 q = wz (is_nlen s + is_ndist s)
  /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB) /\ h26 q = wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB)
  /\ h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108)
  /\ h13 q = wz (code_bits e) /\ h17 q = wz (is_have s) /\ h7 q = wz (code_bits e + 7)
  /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h6 q = wz (ir_bits r) /\ h28 q = wz (ir_bits r)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h12 q = wz (is_nlen s).

Lemma clG_nloop18 : forall f X s c r0 r1 r Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_H18 q ms -> cl_NL18 X s r0 r1 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> ir_left r = ir_left r0 -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  is_wbits s = ix_wb X -> (is_window_blk s <> None -> ix_hasw X = true) -> arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) ->
  (code_val (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) =? 16) = false ->
  0 <= code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= 32 ->
  ir_bits r < code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 7 ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 7 <= ir_bits r + 8 * Z.of_nat f ->
  evt asegs (NBGc (is_nlen s) X Σ s c (NEEDBITS_k f (code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 7) (mkW s c r))
               PC_CL_N18 (cl_QN X s r0 r1)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r1 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS EL Pin Pin1 PWB PWIN POUT EV RCB HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  unfold cl_NL18 in HQ. hred_in HQ.
  destruct HQ as (E5 & E16' & E15 & E14 & E26 & E1 & E10 & E30 & E31 & E13 & E17 & E7 & E27 & E20 & E6 & E28 & E11 & E12).
  subst x5 x16 x15 x14 x26 x1 x10 x30 x31 x13 x17 x7 x27 x20 x6 x28 x11 x12.
  destruct HL as (m & -> & HMEM & HA). hred.
  set (e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) in *.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  (* [A14] 1.4 stores next into +496 after every pull (sd t4,496 at        ) *)
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold iout in OUT. pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_CL_H18.
  zs. br_cases K.
  2:{
      (* [A14] 1.4:           (the 17 / 18 leave stub) *)
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f (code_bits e + 7) s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      apply evt_done. right. exists r. split; [reflexivity|].
      eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMc; [exact HMEM| reflexivity..]| exact HA]. }
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E22' & E2 & E5' & E6' & E3 & E4 & E1' & E8 & E9 & RH1).
  apply (id : _ -> hide _) in RH.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  (* [A14] 1.4 H18 head: srl t4,a1,3; add t4,t4,s5; lb t4; bnez t4 (slow: and t5,a1,7; blt t5,t4) *)
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y29 y30 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 y29 y30 x31) F (wz PC_CL_P18) fc rv mm ro)) end).
  { intros y29 y30. unfold PC_CL_P18. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    (* [A14] 1.4 P18: as P17 *)
    zs. zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia. zs. zs. zs.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 7) s c r) by lia.
      eapply (IH X s c r0 r1 (pullr c r) Σ);
        [ eapply ILOOPc_intro; try reflexivity; [unfold pullr; ired; ma_close_imemcS RT AF m c| exact (AM _ MU WM)]
        | unfold cl_NL18; hred; fold e; rewrite E22', E2, E5', E6'; repeat split; ireg
        | exact XO | exact HS | exact HREGS1 | rewrite E4; exact EL | exact Pin | exact Pin1 | exact PWB | exact PWIN | exact POUT | exact EV
        | fold e; exact RCB | fold e; rewrite E6'; lia | fold e; rewrite E6'; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 7) s c r) by lia. rewrite (Zg_infl_defs.NB_done f (code_bits e + 7) s c (pullr c r)) by (rewrite E6'; lia).
      (* [A14] 1.4:           (N18) *)
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPc_intro; try reflexivity; [unfold pullr; ired; ma_close_imemcS RT AF m c| exact (AM _ MU WM)].
      -- unfold cl_QN; hred. fold e. rewrite EV, E22', E2, E5', E6'.
         repeat split; try reflexivity; try ireg; try (left; reflexivity); try (right; ireg). }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma clG_need : forall X s c r r1 Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r1)) X (mkW s c r1) Σ PC_CL_N q ms -> cl_QV X s r r1 q -> ix_ok X -> IΣ RT X Σ ->
  REGS c r1 -> PATG X (mkW s c r) -> ir_left r1 = ir_left r ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= ir_bits r1 ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= 32 ->
  16 <= code_val (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) ->
  let here := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  evt asegs (NBGc (is_nlen s) X Σ s c (NEEDBITS (code_bits here + cl_nb (code_val here)) (mkW s c r1)) (cl_pcx (code_val here)) (cl_QN X s r r1)) ms.
Proof.
  intros X s c r r1 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP EL KB CB32 V16.
  unfold cl_QV, CLK in HQ. hred_in HQ.
  destruct HQ as (E7 & E13 & E6 & E27 & E20 & E17 & (E5 & E16 & E15 & E14 & E26 & E1 & E10 & E30 & E31 & E12)).
  subst x7 x13 x6 x27 x20 x17 x5 x16 x15 x14 x26 x1 x10 x30 x31 x12.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & _).
  (* [A14] the window facts of PATG, for carrying the window group across the frame store of the 16 path *)
  assert (PWB : is_wbits s = ix_wb X) by exact (Zg_infl_defs.PATG_wb _ _ HP).
  assert (PWIN : is_window_blk s <> None -> ix_hasw X = true) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HP)))))).
  assert (HAV : ir_have r1 < 2^31) by (rewrite Pin in Rnh; lia).
  apply (id : _ -> hide _) in RH.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold iout in OUT. pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *. set (i := dec_idx1 n (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI.
  zhide. unfold PC_CL_N. rewrite Zg_infl_defs.NB_top.
  (* [A14] 1.4 N (       ): li a1,16; beq t2,a1 ->        ; li a1,17; bne t2,a1 ->        ; else the 17 path *)
  zs. zs. br_cases V1.
  {
    assert (EV : code_val e = 16) by (clear - V1 RVAL; lia).
    unfold cl_nb, cl_pcx. fold p n i e. rewrite EV. cbn [Z.eqb Pos.eqb]. unfold PC_CL_N16.
    (*                                             *)
    zs. zs. br_cases K.
    -
      rewrite (Zg_infl_defs.NB_done 8 (code_bits e + 2) s c r1) by lia.
      (*                                      ; then N16 *)
      zs. zs. apply evt_done. left. eexists r1, _. split; [reflexivity|].
      split; [eapply ILOOPc_intro; try reflexivity; [ma_close_imemcS RT AF m c| exact (AM _ MU WM)]|].
      unfold cl_QN. hred. fold p n i e. rewrite EV. cbn [Z.eqb Pos.eqb].
      repeat split; try reflexivity; try ireg; try (left; reflexivity); try (right; ireg).
    - (*                                           ; then H16 (next in t4; the frame's next is forgotten) *)
      zs. zs. zs. unfold hide in RH.
      eapply (clG_nloop16 8%nat X s c r r1 r1 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPc_intro; try reflexivity; [exact (IMEMc_forget _ _ _ _ _ HMEM)| exact HA]
        | unfold cl_NL16; hred; fold p n i e; repeat split; try reflexivity; ireg
        | exact XO | exact HS | exact HREGS | exact EL | exact Pin | exact Pin1 | exact PWB | exact PWIN | exact Pout | exact EV
        | fold p n i e; lia | fold p n i e; lia
        | fold p n i e; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ]. }
  zs. zs. br_cases V2.
  2:{
    assert (EV : code_val e = 17) by (clear - V1 V2 RVAL; lia).
    unfold cl_nb, cl_pcx. fold p n i e. rewrite EV. cbn [Z.eqb Pos.eqb]. unfold PC_CL_N17.
    (*                                             *)
    zs. zs. br_cases K.
    -
      rewrite (Zg_infl_defs.NB_done 8 (code_bits e + 3) s c r1) by lia.
      (*                       ; then N17 *)
      zs. apply evt_done. left. eexists r1, _. split; [reflexivity|].
      split; [eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]|].
      unfold cl_QN. hred. fold p n i e. rewrite EV. cbn [Z.eqb Pos.eqb].
      repeat split; try reflexivity; try ireg; try (left; reflexivity); try (right; ireg).
    - (*                                 ; then H17 *)
      zs. zs. unfold hide in RH.
      eapply (clG_nloop17 8%nat X s c r r1 r1 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold cl_NL17; hred; fold p n i e; repeat split; try reflexivity; ireg
        | exact XO | exact HS | exact HREGS | exact EL | exact Pin | exact Pin1 | exact PWB | exact PWIN | exact Pout | exact EV
        | fold p n i e; lia | fold p n i e; lia
        | fold p n i e; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ]. }
  {
    assert (N16 : (code_val e =? 16) = false) by (apply Z.eqb_neq; clear - V1 RVAL; lia). assert (N17 : (code_val e =? 17) = false) by (apply Z.eqb_neq; clear - V2 RVAL; lia).
    unfold cl_nb, cl_pcx. fold p n i e. rewrite N16, N17. unfold PC_CL_N18.
    (*                                             *)
    zs. zs. br_cases K.
    -
      rewrite (Zg_infl_defs.NB_done 8 (code_bits e + 7) s c r1) by lia.
      (*                       ; then N18 *)
      zs. apply evt_done. left. eexists r1, _. split; [reflexivity|].
      split; [eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]|].
      unfold cl_QN. hred. fold p n i e. rewrite N16.
      repeat split; try reflexivity; try ireg; try (left; reflexivity); try (right; ireg).
    - (*                                 ; then H18 *)
      zs. zs. unfold hide in RH.
      eapply (clG_nloop18 8%nat X s c r r1 r1 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold cl_NL18; hred; fold p n i e; repeat split; try reflexivity; ireg
        | exact XO | exact HS | exact HREGS | exact EL | exact Pin | exact Pin1 | exact PWB | exact PWIN | exact Pout | exact N16
        | fold p n i e; lia | fold p n i e; lia
        | fold p n i e; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ]. }
Qed.
End A_CL1G.
