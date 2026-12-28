(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AFl2.v, with its module paths changed and its addresses moved to libreac/fuzz_knock's ASan build; AB1v's tfibsegs is A/AWalkFw0.v's. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/A/AFl2.v (donor image sha256 61768cf4739b), with its module paths changed and its addresses moved to reac-pw/fuzz_qdisc's ASan build. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AFl0.v (donor image sha256 7093581aab04), with its module paths changed and its addresses moved to libreac/fuzz_scene's ASan build. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_scene/lib/A/AFl0.v (donor image sha256 43654a025fd0), with its module paths changed and its addresses moved to reac-pw/fuzz_qdisc's ASan build. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AFl4.v, with its module paths changed and its addresses moved to libreac/fuzz_knock's ASan build; AB1v's tfibsegs is A/AWalkFw0.v's. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/A/AFl4.v (donor image sha256 61768cf4739b), with its module paths changed and its addresses moved to reac-pw/fuzz_qdisc's ASan build. *)
(* Modified by Theorem Labs, 2026-12: made from projects/reac-pw/fuzz_qdisc/proofs/lib/A/AFl2.v, A/AFl0.v and A/AFl4.v at commit theorem-labs/oss-verify-proofs@eedd214b4ade: AFl2.v's definitions and AFl0.v's tfib_unwind_spec as functions of an image record (AX/Img.v), AFl4.v's window checks and LT35, and the unwind walk's certificate (its runs, checks and facts), which is new. *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YP0j.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YN3v YI04 YO0d.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK04 YA0i YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YG00 YG0a YG01 YG0f YG0v YG0n YG0d.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YL09 YN2j YM05.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AX Require Import Img Cert.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Open Scope Z_scope.
Definition UNW_STK : Z := 144.
Definition BST_SIZE : Z := 2064.
Definition lit8 (a v : Z) : YP09.region := YP09.mkRegion None a (a + 8) 0 0 [YP09.mkChunk a (CVal 8 (SLit v))].
Definition lit4 (a v : Z) : YP09.region := YP09.mkRegion None a (a + 4) 0 0 [YP09.mkChunk a (CVal 4 (SLit v))].
Definition lit1 (a v : Z) : YP09.region := YP09.mkRegion None a (a + 1) 0 0 [YP09.mkChunk a (CVal 1 (SLit v))].
Definition atom8 (a : Z) (n : nat) : YP09.region := YP09.mkRegion None a (a + 8) 0 0 [YP09.mkChunk a (CVal 8 (SOff n 0))].
Definition aT : nat := 32.
Definition aC : nat := 33.
Definition aTOP : nat := 34.
Definition aNFP : nat := 35.
Definition aRA : nat := 36.
Definition aB : nat := 37.
Definition aZ : nat := 38.
Definition aQ : nat := 39.
Definition aHAV : nat := 40.
Definition UF_fixed : list (nat * afact) :=
[ (2%nat, mkAF (kHighMemBeg + UNW_STK) kHighMemEnd 4);
(10%nat, mkAF kHighMemBeg kHighMemEnd 3);
(11%nat, mkAF 0 (2 ^ 64 - 1) 0);
(12%nat, mkAF kHighMemBeg kHighMemEnd 3);
(aT, mkAF 4096 (CEIL_MAX - 4096) 12)       ;
(aC, mkAF 4096 (CEIL_MAX - 256) 3)         ;
(aTOP, mkAF (kHighMemBeg + kStackSpan) kHighMemEnd 12) ].
Definition UF_atoms : list (nat * afact) := UF_fixed ++ [ (aNFP, mkAF 0 (2 ^ 64 - 1) 0); (aRA, mkAF 4096 (2 ^ 64 - 1) 0) ].
Definition UF_conds : list acond := [ mkAC BC_LTU (SOff aTOP (- kStackSpan)) (SOff 12%nat 0) ].
Definition UF0 : facts := mkFacts UF_atoms UF_conds [].
Definition UREGS0 (I : aimg) : list sv :=
sr_set (sr_set (sr_set (sr_set sr_atoms 4%bv (SLit (ai_sym I A_tp))) 13%bv (SLit 0)) 14%bv (SLit 1)) 15%bv (SLit 30).
Definition R_S : YP09.region := YP09.mkRegion (Some 2%nat) (- UNW_STK) 0 (- UNW_STK) 0 [].
Definition R_C : YP09.region := YP09.mkRegion (Some aC) 152 160 0 0 [YP09.mkChunk 152 (CVal 8 (SOff aT 0))].
Definition R_T1 : YP09.region := YP09.mkRegion (Some aT) 8 41 0 0
[YP09.mkChunk 8 (CVal 8 (SOff aTOP 0)); YP09.mkChunk 16 (CVal 8 (SOff aTOP (- kStackSpan))); YP09.mkChunk 40 (CVal 1 (SLit 0))].
Definition R_T2 : YP09.region := YP09.mkRegion (Some aT) t_unwinding (t_unwinding + 1) t_unwinding (t_unwinding + 1)
[YP09.mkChunk t_unwinding (CVal 1 (SLit 0))].
Definition R_O1a0 : YP09.region := YP09.mkRegion (Some 10%nat) 8 12 8 12 [].
Definition R_O1b0 : YP09.region := YP09.mkRegion (Some 10%nat) 16 24 16 24 [].
Definition R_O2 : YP09.region := YP09.mkRegion (Some 10%nat) 2056 2064 2056 2064 [].
Definition R_F (b : nat) : YP09.region := YP09.mkRegion (Some b) (- 16) 0 0 0
[YP09.mkChunk (- 16) (CVal 8 (SOff aNFP 0)); YP09.mkChunk (- 8) (CVal 8 (SOff aRA 0))].
(* the image's code addresses are fixed offsets from its two code bases: UnwindImpl's return site and UnwindFast's
   loop head and exit *)
Definition A_RET (I : aimg) : Z := ai_sym I F_UnwindImpl + 0x11c.
Definition A_LOOP (I : aimg) : Z := ai_sym I F_UnwindFast + 0xc8.
Definition A_EXIT (I : aimg) : Z := ai_sym I F_UnwindFast + 0x104.
Definition UCONST (I : aimg) : smem :=
[ lit1 (ai_sym I A_inited) 1; lit1 (ai_sym I A_tsdk) 1; lit4 (ai_sym I A_tsdk + 4) 0; lit8 (ai_sym I A_tp - 88) (ai_sym I A_tsd);
atom8 (ai_sym I A_tsd) aC; lit8 (ai_sym I A_psz_ptr) (ai_sym I A_psz); lit8 (ai_sym I A_psz) 4096 ].
Definition UMEM0 (I : aimg) : smem := [R_S; R_O1a0; R_O1b0; R_O2; R_F 12%nat] ++ UCONST I ++ [R_C; R_T1; R_T2].
Definition SS_U0 (I : aimg) : sstate := mkSS (ai_sym I F_UnwindImpl) (UREGS0 I) (UMEM0 I) None UF0.
Definition R_S' (I : aimg) : YP09.region := YP09.mkRegion (Some 2%nat) (- UNW_STK) 0 (- UNW_STK) 0
[YP09.mkChunk (-144) (CVal 8 (SOff aTOP 0)); YP09.mkChunk (-136) (CVal 8 (SLit 1)); YP09.mkChunk (-128) (CVal 8 (SLit 0));
YP09.mkChunk (-120) (CVal 8 (SOff 10%nat 0)); YP09.mkChunk (-112) (CVal 8 (SOff 11%nat 0)); YP09.mkChunk (-104) (CVal 8 (SLit 30));
YP09.mkChunk (-96) (CVal 8 (SOff 12%nat 0)); YP09.mkChunk (-88) (CVal 8 (SLit (A_RET I))); YP09.mkChunk (-80) (CVal 8 (SOff 24%nat 0));
YP09.mkChunk (-72) (CVal 8 (SOff 23%nat 0)); YP09.mkChunk (-64) (CVal 8 (SOff 22%nat 0)); YP09.mkChunk (-56) (CVal 8 (SOff 21%nat 0));
YP09.mkChunk (-48) (CVal 8 (SOff 20%nat 0)); YP09.mkChunk (-40) (CVal 8 (SOff 19%nat 0)); YP09.mkChunk (-32) (CVal 8 (SOff 18%nat 0));
YP09.mkChunk (-24) (CVal 8 (SOff 9%nat 0)); YP09.mkChunk (-16) (CVal 8 (SOff 8%nat 0)); YP09.mkChunk (-8) (CVal 8 (SOff 1%nat 0))].
Definition R_O1a (z : sv) : YP09.region := YP09.mkRegion (Some 10%nat) 8 12 8 12 [YP09.mkChunk 8 (CVal 4 z)].
Definition R_O1b : YP09.region := YP09.mkRegion (Some 10%nat) 16 24 16 24 [YP09.mkChunk 16 (CVal 8 (SOff 11%nat 0))].
Definition R_O2' : YP09.region := YP09.mkRegion (Some 10%nat) 2056 2064 2056 2064 [YP09.mkChunk 2056 (CVal 8 (SOff 12%nat 0))].
Definition R_T2' : YP09.region := YP09.mkRegion (Some aT) t_unwinding (t_unwinding + 1) t_unwinding (t_unwinding + 1)
[YP09.mkChunk t_unwinding (CVal 1 (SLit 1))].
Definition LFIX (I : aimg) : smem := [R_S' I; R_O1b; R_O2'] ++ UCONST I ++ [R_C; R_T1; R_T2'].
Definition R_Q : YP09.region := YP09.mkRegion (Some aQ) 0 8 0 8 [].
Definition LREGS (I : aimg) : list sv :=
[SLit 0; SLit (A_RET I); SOff 2 (-144); SOff 3 0; SLit (ai_sym I A_tp); SOff 10 2047; SOff 12 0; SOff 7 0; SLit 30; SOff aTOP (-16); SOff 10 0; SOff 11 0; SOff aB 0;
SLit 4096; SOff 10 16; SOff aZ 0; SOff aHAV 0; SOff (S aHAV) 0; SLit (ai_sym I A_psz); SOff 10 0; SLit 0; SLit 1; SOff aTOP 0; SOff aT 0; SOff aT 2047;
SOff 25 0; SOff 26 0; SOff 27 0; SOff 28 0; SOff 29 0; SOff 30 0; SOff 31 0]%nat.
Definition LATOMS : list (nat * afact) :=
UF_atoms ++ [(aB, mkAF kHighMemBeg kHighMemEnd 3); (aZ, mkAF 1 30 0); (aQ, mkAF kHighMemBeg kHighMemEnd 3);
(aHAV, mkAF 0 (2 ^ 64 - 1) 0); (S aHAV, mkAF 0 (2 ^ 64 - 1) 0)].
Definition LCONDS : list acond := [mkAC Instr.BC_LTU (SOff 12%nat 0) (SOff aTOP (-16))] ++ UF_conds.
Definition LALIAS : sv * sv := (SAlu Instr.ALU_ADD (SOff 10%nat 16) (SAlu Instr.ALU_SLL (SOff aZ 0) (SLit 3)), SOff aQ 0).
Definition LF0 : facts := mkFacts LATOMS LCONDS [].
Definition LF : facts := mkFacts LATOMS LCONDS [LALIAS].
Definition LMEM (I : aimg) : smem := R_F aB :: R_O1a (SOff aZ 0) :: LFIX I.
Definition S_L (I : aimg) : sstate := mkSS (A_LOOP I) (LREGS I) (LMEM I) None LF.
Definition R_Fb (b : nat) : YP09.region := YP09.mkRegion (Some b) (- 8) 0 0 0 [YP09.mkChunk (- 8) (CVal 8 (SOff aRA 0))].
Definition LATOMSB : list (nat * afact) :=
UF_fixed ++ [(aRA, mkAF 0 4095 0); (aB, mkAF kHighMemBeg kHighMemEnd 3); (aZ, mkAF 1 30 0); (aQ, mkAF kHighMemBeg kHighMemEnd 3);
(aHAV, mkAF 0 (2 ^ 64 - 1) 0); (S aHAV, mkAF 0 (2 ^ 64 - 1) 0)].
Definition LFB : facts := mkFacts LATOMSB LCONDS [].
Definition LMEMB (I : aimg) : smem := R_Fb aB :: R_O1a (SOff aZ 0) :: LFIX I.
Definition S_LB (I : aimg) : sstate := mkSS (A_LOOP I) (LREGS I) (LMEMB I) None LFB.
Definition XREGS (I : aimg) : list sv :=
[SLit 0; SLit (A_RET I); SOff 2 (-144); SOff 3 0; SLit (ai_sym I A_tp); SOff 10 2047; SOff 12 0; SOff 7 0; SLit 30; SOff aTOP (-16); SOff 10 0; SOff 11 0; SOff aHAV 0;
SLit 4096; SOff 44 0; SOff (S aHAV) 0; SOff (S (S aHAV)) 0; SOff (S (S (S aHAV))) 0; SLit (ai_sym I A_psz); SOff 10 0; SLit 0; SLit 1; SOff aTOP 0; SOff aT 0;
SOff aT 2047; SOff 25 0; SOff 26 0; SOff 27 0; SOff 28 0; SOff 29 0; SOff 30 0; SOff 31 0]%nat.
Definition XATOMS : list (nat * afact) :=
UF_fixed ++ [(aZ, mkAF 1 30 0); (aHAV, mkAF 0 (2 ^ 64 - 1) 0); (S aHAV, mkAF 0 (2 ^ 64 - 1) 0); (S (S aHAV), mkAF 0 (2 ^ 64 - 1) 0);
(S (S (S aHAV)), mkAF 0 (2 ^ 64 - 1) 0); (44%nat, mkAF 0 (2 ^ 64 - 1) 0)].
Definition XF : facts := mkFacts XATOMS UF_conds [].
Definition XMEM (I : aimg) : smem := R_O1a (SOff aZ 0) :: LFIX I.
Definition S_X (I : aimg) : sstate := mkSS (A_EXIT I) (XREGS I) (XMEM I) None XF.
Definition addQ (s : sstate) : sstate := mkSS (ss_pc s) (ss_regs s) (R_Q :: ss_mem s) (ss_resv s) (ss_facts s).
Definition LT35 (j : nat) : bool := (j <? 35)%nat.
Definition WSKX : list (option nat * Z * Z) :=
[(Some 2%nat, - UNW_STK, 0); (Some 10%nat, 8, 12); (Some 10%nat, 16, 24); (Some 10%nat, 2056, 2064); (Some aT, t_unwinding, t_unwinding + 1)].
Definition WSK : list (option nat * Z * Z) := WSKX ++ [(Some aQ, 0, 8)].
Definition wsk_ok (sk : list (option nat * Z * Z)) (rs : smem) : bool :=
forallb (fun t => existsb (win_eqb t) sk || (snd t <=? snd (fst t))) (windows rs).
Section b. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
(* A/AFl0.v's tfib_unwind_spec over the record I *)
Definition unw_spec (I : aimg) : Prop :=
forall (W : world (ai_segs I)) (ly : alayout) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model)
(this pc0 bp ra0 nfp0 : Z) (ch : list (Z * Z * Z)),
let H := w_H W in let m := mrestrict H mem in
let sp := bv_unsigned (getr regs 2) in let T := ly_T ly in
layout_ok ly -> img_coverI I ly ->
getr regs 10 = Z_to_bv 64 this -> getr regs 11 = Z_to_bv 64 pc0 -> getr regs 12 = Z_to_bv 64 bp ->
getr regs 13 = Z_to_bv 64 0 -> getr regs 14 = Z_to_bv 64 1 -> getr regs 15 = Z_to_bv 64 30 ->
getr regs 4 = Z_to_bv 64 (ai_sym I A_tp) -> YK0s.ret_ok (getr regs 1) -> 0 <= pc0 < 2 ^ 64 ->
val_mem (ai_segs I) m (ai_sym I A_inited) 1 1 -> val_mem (ai_segs I) m (ai_sym I A_tsdk) 1 1 ->
val_mem (ai_segs I) m (ai_sym I A_tsdk + 4) 4 0 ->
val_mem (ai_segs I) m (ai_sym I A_tp - 88) 8 (ai_sym I A_tsd) -> val_mem (ai_segs I) m (ai_sym I A_tsd) 8 (ly_C ly) ->
val_mem (ai_segs I) m (ly_C ly + 152) 8 T -> val_mem (ai_segs I) m (T + 40) 1 0 ->
val_mem (ai_segs I) m (T + 8) 8 (ly_top ly) -> val_mem (ai_segs I) m (T + 16) 8 (ly_bot ly) ->
val_mem (ai_segs I) m (T + t_unwinding) 1 0 -> apresent H mem (T + t_unwinding) ->
val_mem (ai_segs I) m (ai_sym I A_psz_ptr) 8 (ai_sym I A_psz) -> val_mem (ai_segs I) m (ai_sym I A_psz) 8 4096 ->
sp mod 16 = 0 -> ly_stk_lo ly <= sp - UNW_STK -> (forall a, sp - UNW_STK <= a < sp -> apresent H mem a) ->
this mod 8 = 0 -> ly_stk_lo ly <= this -> this + BST_SIZE <= sp - UNW_STK \/ sp <= this ->
(forall a, this <= a < this + BST_SIZE -> apresent H mem a) ->
this + BST_SIZE <= bp - 16 -> sp <= bp - 16 -> ly_bot ly < bp -> bp <= ly_stk_hi ly -> bp mod 8 = 0 ->
rdword (aview (ai_segs I) H mem) (bp - 8) = Some ra0 -> rdword (aview (ai_segs I) H mem) (bp - 16) = Some nfp0 -> 4096 <= ra0 ->
(if bp + 16 <? ly_top ly
then (if bad_next bp (ly_top ly) nfp0 then ch = [] else bp + 16 <= nfp0 /\ fpchain (rdword (aview (ai_segs I) H mem)) nfp0 (ly_top ly) ch)
else ch = []) ->
SRr (ai_segs I) W (mkCfg (mkst regs (Z_to_bv 64 (ai_sym I F_UnwindImpl)) mem (seg_rom (ai_segs I))) md)
(fun W' c' => W' = W /\ exists regs' mem' mat,
c' = mkCfg (mkst regs' (getr regs 1) mem' (seg_rom (ai_segs I))) (with_vm_backing (m_vm_lazy md) mat md) /\
regs_preserved regs regs' /\
(forall x : word, ~ (sp - UNW_STK <= bv_unsigned x < sp) -> ~ (this + 8 <= bv_unsigned x < this + 12) ->
~ (this + 16 <= bv_unsigned x < this + 16 + 8 * 30) -> ~ (this + 2056 <= bv_unsigned x < this + BST_SIZE) ->
mem' x = mem x) /\
(forall a, apresent H mem a -> apresent H mem' a) /\
let tr := if bp + 16 <? ly_top ly then unwind_of_chain pc0 ((bp, ra0, nfp0) :: ch) else [pc0] in
val_mem (ai_segs I) (mrestrict H mem') (this + 8) 4 (Z.of_nat (length tr)) /\
(forall i, (i < length tr)%nat -> val_mem (ai_segs I) (mrestrict H mem') (this + 16 + 8 * Z.of_nat i) 8 (nth i tr 0)) /\
val_mem (ai_segs I) (mrestrict H mem') (this + 2056) 8 bp).
End b.
Abbreviation cM := (mkAC BC_GEU (SOff 12 0) (SOff 34 (-16))) (only parsing).
Abbreviation cZ := (mkAC BC_GEU (SOff 38 0) (SLit 30)) (only parsing).
Abbreviation cRA := (mkAC BC_EQ (SOff 36 0) (SOff 11 0)) (only parsing).
Abbreviation cNB := (mkAC BC_GEU (SOff 37 0) (SOff 35 0)) (only parsing).
Abbreviation cTOP := (mkAC BC_GEU (SOff 35 0) (SOff 34 (-16))) (only parsing).
Abbreviation cAL := (mkAC BC_EQ (SAlu ALU_AND (SOff 35 0) (SLit 7)) (SLit 0)) (only parsing).
(* Each symbolic run of the walk, named by its site, and computed once: m = unw_main, x = exit_ok, b = break_ok,
   l and q = loop_ok on its paths without and with a new trace entry; a name that ends in x ends at the exit, in L at
   the loop head. *)
Record uruns := mkUruns {
u_m1 : sstate * run_status; u_mX : sstate * run_status; u_mL : sstate * run_status; u_x1 : sstate * run_status;
u_bA : sstate * run_status; u_bB : sstate * run_status; u_l1x : sstate * run_status; u_l1 : sstate * run_status;
u_l2 : sstate * run_status; u_l3x : sstate * run_status; u_l3 : sstate * run_status; u_l4x : sstate * run_status;
u_l4 : sstate * run_status; u_l5L : sstate * run_status; u_l5x : sstate * run_status; u_q1 : sstate * run_status;
u_q2 : sstate * run_status; u_q3x : sstate * run_status; u_q3 : sstate * run_status; u_q4x : sstate * run_status;
u_q4 : sstate * run_status; u_q5L : sstate * run_status; u_q5x : sstate * run_status }.
Definition runs (I : aimg) : uruns :=
let g := ai_segs I in let t := ai_rtA I in let X := A_EXIT I in let L := A_LOOP I in
let m1 := sym_runN g t FUEL (SS_U0 I) in
let mX := sym_run_toN g t FUEL X (add_cond (fst m1) cM) in let mL := sym_run_toN g t FUEL L (add_cond (fst m1) (negk cM)) in
let x1 := sym_runN g t FUEL (S_X I) in
let bA := sym_run_toN g t FUEL X (add_cond (S_LB I) cZ) in let bB := sym_run_toN g t FUEL X (add_cond (S_LB I) (negk cZ)) in
let l1x := sym_run_toN g t FUEL X (add_cond (S_L I) cZ) in let l1 := sym_runN g t FUEL (add_cond (S_L I) (negk cZ)) in
let l2 := sym_runN g t FUEL (add_cond (fst l1) cRA) in
let l3x := sym_run_toN g t FUEL X (add_cond (fst l2) cNB) in let l3 := sym_runN g t FUEL (add_cond (fst l2) (negk cNB)) in
let l4x := sym_run_toN g t FUEL X (add_cond (fst l3) cTOP) in let l4 := sym_runN g t FUEL (add_cond (fst l3) (negk cTOP)) in
let l5L := sym_run_toN g t FUEL L (add_cond (fst l4) cAL) in let l5x := sym_run_toN g t FUEL X (add_cond (fst l4) (negk cAL)) in
let q1 := sym_runN g t FUEL (add_cond (fst l1) (negk cRA)) in let q2 := sym_runN g t FUEL (addQ (fst q1)) in
let q3x := sym_run_toN g t FUEL X (add_cond (fst q2) cNB) in let q3 := sym_runN g t FUEL (add_cond (fst q2) (negk cNB)) in
let q4x := sym_run_toN g t FUEL X (add_cond (fst q3) cTOP) in let q4 := sym_runN g t FUEL (add_cond (fst q3) (negk cTOP)) in
let q5L := sym_run_toN g t FUEL L (add_cond (fst q4) cAL) in let q5x := sym_run_toN g t FUEL X (add_cond (fst q4) (negk cAL)) in
mkUruns m1 mX mL x1 bA bB l1x l1 l2 l3x l3 l4x l4 l5L l5x q1 q2 q3x q3 q4x q4 q5L q5x.
(* The checks at the sites: a run (rX with the frame windows WSKX, rQ with WSK and the new trace entry), an exit
   site (xs) and a loop-head site (ls), the post-state of exit_ok's return (xpost), and the order of the image's
   constants (uord). *)
Definition rX (s0 : sstate) (r : sstate * run_status) : bool :=
not_ecall (snd r) && wsk_ok WSKX (ss_mem s0) && wins_eqb (windows (ss_mem (fst r))) (windows (ss_mem s0)).
Definition rQ (s0 : sstate) (r : sstate * run_status) : bool :=
not_ecall (snd r) && wsk_ok WSK (ss_mem s0) && wins_eqb (windows (ss_mem (fst r))) (windows (ss_mem s0)) &&
chunk_is (fst r) 0 0 (Some 39%nat) 0 8 (SOff 36 0).
Definition xs (I : aimg) (s : sstate) (idx : nat) (e : sv) : bool :=
(ss_pc s =? A_EXIT I) && reabs_check LT35 s (XREGS I) XF && submemb (LFIX I) (ss_mem s) && chunk_is s idx 0 (Some 10%nat) 8 4 e.
Definition ls (I : aimg) (s : sstate) (G : facts) (idx : nat) (e e12 e15 : sv) : bool :=
(ss_pc s =? A_LOOP I) && reabs_check LT35 s (LREGS I) G && submemb (LFIX I) (ss_mem s) && chunk_is s idx 0 (Some 10%nat) 8 4 e &&
reg_is s 12%bv e12 && reg_is s 15%bv e15.
Definition xpost (I : aimg) (s : sstate) : bool :=
ret_b (ai_rtA I) s && reg_is s 1%bv (SOff 1 0) && reg_is s 2%bv (SOff 2 0) && reg_is s 3%bv (SOff 3 0) &&
reg_is s 4%bv (SLit (ai_sym I A_tp)) && reg_is s 8%bv (SOff 8 0) && reg_is s 9%bv (SOff 9 0) && reg_is s 18%bv (SOff 18 0) &&
reg_is s 19%bv (SOff 19 0) && reg_is s 20%bv (SOff 20 0) && reg_is s 21%bv (SOff 21 0) && reg_is s 22%bv (SOff 22 0) &&
reg_is s 23%bv (SOff 23 0) && reg_is s 24%bv (SOff 24 0) && reg_is s 25%bv (SOff 25 0) && reg_is s 26%bv (SOff 26 0) &&
reg_is s 27%bv (SOff 27 0) && chunk_is s 13 0 (Some aT) t_unwinding 1 (SLit 0) && chunk_is s 0 0 (Some 10%nat) 8 4 (SOff 38 0) &&
chunk_is s 2 0 (Some 10%nat) 16 8 (SOff 11 0) && chunk_is s 3 0 (Some 10%nat) 2056 8 (SOff 12 0).
Definition uord (I : aimg) : bool :=
(ai_sym I A_psz_ptr + 8 <=? ai_sym I A_tsdk) && (ai_sym I A_tsdk + 8 <=? ai_sym I A_inited) &&
(ai_sym I A_inited + 1 <=? ai_sym I A_psz) && (ai_sym I A_psz + 8 <=? ai_sym I A_tp - 88) && (ai_sym I A_tp - 80 <=? ai_sym I A_tsd).
Lemma rX_e : forall s0 r, rX s0 r = true ->
not_ecall (snd r) = true /\ wsk_ok WSKX (ss_mem s0) = true /\ windows (ss_mem (fst r)) = windows (ss_mem s0).
Proof. intros s0 r H. unfold rX in H. csplit H. split; [assumption|]. split; [assumption | apply wins_eqb_eq; assumption]. Qed.
Lemma rQ_e : forall s0 r, rQ s0 r = true ->
not_ecall (snd r) = true /\ wsk_ok WSK (ss_mem s0) = true /\ windows (ss_mem (fst r)) = windows (ss_mem s0) /\
chunk_is (fst r) 0 0 (Some 39%nat) 0 8 (SOff 36 0) = true.
Proof. intros s0 r H. unfold rQ in H. csplit H. split; [assumption|]. split; [assumption|]. split; [apply wins_eqb_eq; assumption | assumption]. Qed.
Lemma xs_e : forall I s idx e, xs I s idx e = true ->
ss_pc s = A_EXIT I /\ reabs_check LT35 s (XREGS I) XF = true /\ submem (LFIX I) (ss_mem s) /\ chunk_is s idx 0 (Some 10%nat) 8 4 e = true.
Proof.
intros I s idx e H. unfold xs in H. csplit H.
split; [apply Z.eqb_eq; assumption|]. split; [assumption|]. split; [apply submemb_sound; assumption | assumption].
Qed.
Lemma ls_e : forall I s G idx e e12 e15, ls I s G idx e e12 e15 = true ->
ss_pc s = A_LOOP I /\ reabs_check LT35 s (LREGS I) G = true /\ submem (LFIX I) (ss_mem s) /\
chunk_is s idx 0 (Some 10%nat) 8 4 e = true /\ reg_is s 12%bv e12 = true /\ reg_is s 15%bv e15 = true.
Proof.
intros I s G idx e e12 e15 H. unfold ls in H. csplit H.
split; [apply Z.eqb_eq; assumption|]. split; [assumption|]. split; [apply submemb_sound; assumption|]. auto.
Qed.
Lemma uord_e : forall I, uord I = true ->
ai_sym I A_psz_ptr + 8 <= ai_sym I A_tsdk /\ ai_sym I A_tsdk + 8 <= ai_sym I A_inited /\ ai_sym I A_inited + 1 <= ai_sym I A_psz /\
ai_sym I A_psz + 8 <= ai_sym I A_tp - 88 /\ ai_sym I A_tp - 80 <= ai_sym I A_tsd.
Proof. intros I H. unfold uord in H. csplit H. rewrite !Z.leb_le in *. auto. Qed.
Record UnwFacts (I : aimg) (R : uruns) : Prop := {
f_seed : regions_wf (UMEM0 I) = true; f_lfa : mem_atoms_lt 35 (LFIX I) = true; f_lfw : regions_wf (LFIX I) = true;
f_uord : uord I = true;
f_m1 : rX (SS_U0 I) (u_m1 R) = true;
f_mX : rX (add_cond (fst (u_m1 R)) cM) (u_mX R) = true; f_mXs : xs I (fst (u_mX R)) 1 (SLit 1) = true;
f_mL : rX (add_cond (fst (u_m1 R)) (negk cM)) (u_mL R) = true; f_mLs : ls I (fst (u_mL R)) LF0 1 (SLit 1) (SOff 12 0) (SLit 1) = true;
f_x1 : rX (S_X I) (u_x1 R) = true; f_xp : xpost I (fst (u_x1 R)) = true;
f_bA : rX (add_cond (S_LB I) cZ) (u_bA R) = true; f_bAs : xs I (fst (u_bA R)) 1 (SOff 38 0) = true;
f_bB : rX (add_cond (S_LB I) (negk cZ)) (u_bB R) = true; f_bBs : xs I (fst (u_bB R)) 1 (SOff 38 0) = true;
f_l1x : rX (add_cond (S_L I) cZ) (u_l1x R) = true; f_l1xs : xs I (fst (u_l1x R)) 1 (SOff 38 0) = true;
f_l1 : rX (add_cond (S_L I) (negk cZ)) (u_l1 R) = true;
f_l2 : rX (add_cond (fst (u_l1 R)) cRA) (u_l2 R) = true;
f_l3x : rX (add_cond (fst (u_l2 R)) cNB) (u_l3x R) = true; f_l3xs : xs I (fst (u_l3x R)) 1 (SOff 38 0) = true;
f_l3 : rX (add_cond (fst (u_l2 R)) (negk cNB)) (u_l3 R) = true;
f_l4x : rX (add_cond (fst (u_l3 R)) cTOP) (u_l4x R) = true; f_l4xs : xs I (fst (u_l4x R)) 1 (SOff 38 0) = true;
f_l4 : rX (add_cond (fst (u_l3 R)) (negk cTOP)) (u_l4 R) = true;
f_l5L : rX (add_cond (fst (u_l4 R)) cAL) (u_l5L R) = true;
f_l5Lb : ls I (fst (u_l5L R)) LFB 1 (SOff 38 0) (SOff 35 0) (SOff 38 0) = true;
f_l5Ll : ls I (fst (u_l5L R)) LF0 1 (SOff 38 0) (SOff 35 0) (SOff 38 0) = true;
f_l5x : rX (add_cond (fst (u_l4 R)) (negk cAL)) (u_l5x R) = true; f_l5xs : xs I (fst (u_l5x R)) 1 (SOff 38 0) = true;
f_q1 : rX (add_cond (fst (u_l1 R)) (negk cRA)) (u_q1 R) = true;
f_q1m : sm_eqb (ss_mem (fst (u_q1 R))) (R_F aB :: R_O1a (SOff 38 1) :: LFIX I) = true;
f_q2 : rQ (addQ (fst (u_q1 R))) (u_q2 R) = true;
f_q3x : rQ (add_cond (fst (u_q2 R)) cNB) (u_q3x R) = true; f_q3xs : xs I (fst (u_q3x R)) 2 (SOff 38 1) = true;
f_q3 : rQ (add_cond (fst (u_q2 R)) (negk cNB)) (u_q3 R) = true;
f_q4x : rQ (add_cond (fst (u_q3 R)) cTOP) (u_q4x R) = true; f_q4xs : xs I (fst (u_q4x R)) 2 (SOff 38 1) = true;
f_q4 : rQ (add_cond (fst (u_q3 R)) (negk cTOP)) (u_q4 R) = true;
f_q5L : rQ (add_cond (fst (u_q4 R)) cAL) (u_q5L R) = true;
f_q5Lb : ls I (fst (u_q5L R)) LFB 2 (SOff 38 1) (SOff 35 0) (SOff 38 1) = true;
f_q5Ll : ls I (fst (u_q5L R)) LF0 2 (SOff 38 1) (SOff 35 0) (SOff 38 1) = true;
f_q5x : rQ (add_cond (fst (u_q4 R)) (negk cAL)) (u_q5x R) = true; f_q5xs : xs I (fst (u_q5x R)) 2 (SOff 38 1) = true }.
(* The certificate: every fact above as one boolean, which only an instance evaluates (each run once, in runs). *)
Definition unw_checks (I : aimg) (R : uruns) : bool :=
regions_wf (UMEM0 I) && mem_atoms_lt 35 (LFIX I) && regions_wf (LFIX I) && uord I &&
rX (SS_U0 I) (u_m1 R) &&
rX (add_cond (fst (u_m1 R)) cM) (u_mX R) && xs I (fst (u_mX R)) 1 (SLit 1) &&
rX (add_cond (fst (u_m1 R)) (negk cM)) (u_mL R) && ls I (fst (u_mL R)) LF0 1 (SLit 1) (SOff 12 0) (SLit 1) &&
rX (S_X I) (u_x1 R) && xpost I (fst (u_x1 R)) &&
rX (add_cond (S_LB I) cZ) (u_bA R) && xs I (fst (u_bA R)) 1 (SOff 38 0) &&
rX (add_cond (S_LB I) (negk cZ)) (u_bB R) && xs I (fst (u_bB R)) 1 (SOff 38 0) &&
rX (add_cond (S_L I) cZ) (u_l1x R) && xs I (fst (u_l1x R)) 1 (SOff 38 0) &&
rX (add_cond (S_L I) (negk cZ)) (u_l1 R) &&
rX (add_cond (fst (u_l1 R)) cRA) (u_l2 R) &&
rX (add_cond (fst (u_l2 R)) cNB) (u_l3x R) && xs I (fst (u_l3x R)) 1 (SOff 38 0) &&
rX (add_cond (fst (u_l2 R)) (negk cNB)) (u_l3 R) &&
rX (add_cond (fst (u_l3 R)) cTOP) (u_l4x R) && xs I (fst (u_l4x R)) 1 (SOff 38 0) &&
rX (add_cond (fst (u_l3 R)) (negk cTOP)) (u_l4 R) &&
rX (add_cond (fst (u_l4 R)) cAL) (u_l5L R) &&
ls I (fst (u_l5L R)) LFB 1 (SOff 38 0) (SOff 35 0) (SOff 38 0) &&
ls I (fst (u_l5L R)) LF0 1 (SOff 38 0) (SOff 35 0) (SOff 38 0) &&
rX (add_cond (fst (u_l4 R)) (negk cAL)) (u_l5x R) && xs I (fst (u_l5x R)) 1 (SOff 38 0) &&
rX (add_cond (fst (u_l1 R)) (negk cRA)) (u_q1 R) &&
sm_eqb (ss_mem (fst (u_q1 R))) (R_F aB :: R_O1a (SOff 38 1) :: LFIX I) &&
rQ (addQ (fst (u_q1 R))) (u_q2 R) &&
rQ (add_cond (fst (u_q2 R)) cNB) (u_q3x R) && xs I (fst (u_q3x R)) 2 (SOff 38 1) &&
rQ (add_cond (fst (u_q2 R)) (negk cNB)) (u_q3 R) &&
rQ (add_cond (fst (u_q3 R)) cTOP) (u_q4x R) && xs I (fst (u_q4x R)) 2 (SOff 38 1) &&
rQ (add_cond (fst (u_q3 R)) (negk cTOP)) (u_q4 R) &&
rQ (add_cond (fst (u_q4 R)) cAL) (u_q5L R) &&
ls I (fst (u_q5L R)) LFB 2 (SOff 38 1) (SOff 35 0) (SOff 38 1) &&
ls I (fst (u_q5L R)) LF0 2 (SOff 38 1) (SOff 35 0) (SOff 38 1) &&
rQ (add_cond (fst (u_q4 R)) (negk cAL)) (u_q5x R) && xs I (fst (u_q5x R)) 2 (SOff 38 1).
Definition unw_cert (I : aimg) : bool := unw_checks I (runs I).
Lemma unw_checks_sound : forall I R, unw_checks I R = true -> UnwFacts I R.
Proof. intros I R H. unfold unw_checks in H. csplit H. constructor; assumption. Qed.
Lemma unw_cert_sound : forall I, unw_cert I = true -> UnwFacts I (runs I).
Proof. intros I. exact (unw_checks_sound I (runs I)). Qed.
