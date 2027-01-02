(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: from proofs/cgif/cgif_file_fuzzer/lib/DGgi.v (a working branch, file sha256 1c4f1e200062) onto omx-clap-core/fuzz_preset's asan image (unstripped fuzz_preset.asan, sha256 f0d2e8d40c7e; pin d83eb25dbf0d); module paths changed; its 45 image addresses moved by code-verified function pairs (45 port_addr_check e55e1b52a8a0 MAPS predictions, each code one re-derived by the internal file funcpair.py; 0 code pcs the tool read as sizes, by the internal file funcpair.py); 2 hand maps (the internal file agreloc-resolve-A.tsv, each with its evidence: pinned image bytes, YImgTop, the unit AF twin); no other numeral changed. *)
(* Modified by Theorem Labs, 2026-10: relocated from the old pin A (pinned fuzz_preset.asan d83eb25dbf0d, twin f0d2e8d40c7e; this file) to A' (#102 pin 1be0f53d96cb, twin bff8519bbe3e) by the relocation route of record, frozen alreloc 0474699fc83547e0 (a working branch), --assume-source, --resolve the internal file resolve-102.txt (2 lines name this file); 45 numerals changed. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: from the first lemma on lia is YM05.v's lf_lia_fast, which tries without the
   equations of quotients and remainders first; the tactic off_by tries off_T, the lemma that mostly fits, first and
   with only the facts that it needs. *)
(* The seed and the frame facts of the frame-generic Deallocate walk, the quarantine arm whose last batch has room
   (the DG* files, generalized from YFgi / YFfv / YFgc / YFge / YFfy / YFfu: the same segment scripts with the
   caller's frame made abstract).

   The walk starts at Deallocate's first instruction (A_Deallocate) with the caller's frame abstract.  Over the
   virtual register file regs0 of the walk's environment (Ereg regs0 XW):
     atom 1 = the return pc, atom 2 = Deallocate's entry sp (sp0), atom 10 = the pointer p, atom aINST = the
     allocator instance (this), atom aBP = the trace buffer, atom aSO = the BufferedStackTrace object, atoms 3, 8,
     9, 18-27 = the caller's gp and callee-saved registers.
   REGS_G is the register file at the entry (a0 = this, a1 = p, a2 = a3 = 0, a4 = the stack object,
   a5 = FROM_MALLOC); the actual entry registers are [regsU].  The regions keep the indices of the released state
   at Deallocate's entry (YFgc, after the unwinder): the stack object (aSO), the scratch window of DFSTACK bytes
   below sp0, two empty slots (the free interceptor's internal-allocator map cell and its top-of-frame window) and
   YFgi.REG0's tail, with the instance's quarantine fields (TFIB_INST + 0x318, + 0x328) based at aINST.
   The released walk's offsets are relative to the free interceptor's entry sp; Deallocate's entry sp is 2128
   (IFRAME) below it, so every stack offset moves by 2128: QuarantineChunk's sp 2176 -> 48, Quarantine::Put's sp
   2208 -> 80, the stack object 2128 / 2120 / 2112 -> aSO / aSO + 8 / aBP. *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s YO0d.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YP0j.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK04 YA0i YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YG00 YG0a YG01 YG0f YG0v YG0n YG0d.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A Require Import AB1v AB1q AB1t AF0l AF0m AF0x AFl0.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YO0a.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A Require Import AB1w AE3d AFeq.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A Require Import DGbase.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Ltac ceil := try (let H := fresh "CR" in let H2 := fresh "CR" in pose proof (proj1 (@YG0f.ASAN_CEIL_range _)) as H; pose proof H as H2; unfold YG0f.ASAN_CEIL in H2).
Local Set Warnings "-abstract-large-number".
Open Scope Z_scope.
Set Printing Depth 100. Set Printing Width 200.
Ltac numconst := ceil; unfold zone3, zone3cases, TFIB_IMG_LO, kLowShadowBeg, kHighMemBeg, kHighMemEnd, ASAN_CEIL, kThreadObjSize, kSpaceSize, kPrimResvSize, kNodesBlockSize, kStoreBlockSize,
t_qc, t_cache, t_unwinding, t_stats, DFSTACK, TFIB_IMG_END, UNW_STK, BST_SIZE, DEP_STK, IAL_STK, SHADOW_OFF,
TFIB_IAL_LO, TFIB_IAL_HI, TFIB_IAL_W, TFIB_IAL_FLAG, TFIB_TP, TFIB_TSD in *.
Section c. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Section WF.
Variables (W : world tfibsegs) (ly : alayout).
Variables (regs0 : bvmap 5 word) (mem0 : word -> option byte) (md0 : Model) (tr : list Z).
Variables (p nn hb1 : Z) (q : qcache) (lastb : batch) (j1 j2 j3 : Z).
(* The registers at Deallocate's entry, over the virtual regs0 of E0 (REGS_G). *)
Variable regsU : bvmap 5 word.
Variable mat0 : list word.
(* to the end of this section: YM05.v's lia that tries without the equations of quotients and remainders first *)
Local Ltac Lia.lia ::= YM05.lf_lia_fast.
Let sp0 : Z := bv_unsigned (getr regs0 2).
Let SOv : Z := bv_unsigned (getr regs0 13).
Let BPv : Z := bv_unsigned (getr regs0 12).
Let INSTv : Z := bv_unsigned (getr regs0 11).
Let T : Z := ly_T ly.
Let SB : Z := ly_space ly.
Definition LENv : Z := Z.of_nat (length tr).
Definition IMv : Z := 0xac0c0 + 8 * (p / 2 ^ 32).
Definition HWv : Z := 2 + 256 * hb1.
Definition SPv : Z := SHADOW_OFF + p / 8.
Definition N8v : Z := (nn + 7) / 8 * 8.
Definition CNT8v : Z := N8v / 8.
Definition Bv : Z := SB + b_self lastb.
Definition BBv : Z := b_bytes lastb.
Definition BCv : Z := Z.of_nat (length (b_items lastb)).
Definition SLOTv : Z := Bv + 24 + 8 * BCv.
Definition QSv : Z := Z.of_nat (length (qc_list q)).
Definition QFv : Z := match qc_list q with [] => 0 | b :: _ => SB + b_self b end.
Definition QBv : Z := qc_bytes q.
Definition XW : list word :=
[ w64 T; w64 (ly_C ly); w64 SB; w64 (ly_top ly); w64 LENv;
w64 IMv; w64 HWv; w64 nn; w64 SHADOW_OFF; w64 SPv; w64 N8v; w64 CNT8v;
w64 Bv; w64 BBv; w64 BCv; w64 SLOTv; w64 QSv; w64 QFv; w64 QBv;
w64 j1; w64 j2; w64 j3 ].
Definition E0 : env := Ereg regs0 XW.
Lemma Er (k : nat) (r : bv 5) : Z.of_nat k = bv_unsigned r -> ew E0 k = getr regs0 r.
Proof. intros Hk. exact (ew_Ereg_nat regs0 XW k r Hk). Qed.
Lemma E2 : ew E0 2 = getr regs0 2. Proof. exact (Er 2 2%bv eq_refl). Qed.
Lemma E1 : ew E0 1 = getr regs0 1. Proof. exact (Er 1 1%bv eq_refl). Qed.
Lemma E8 : ew E0 8 = getr regs0 8. Proof. exact (Er 8 8%bv eq_refl). Qed.
Lemma E10 : ew E0 10 = getr regs0 10. Proof. exact (Er 10 10%bv eq_refl). Qed.
Lemma E11 : ew E0 11 = getr regs0 11. Proof. exact (Er 11 11%bv eq_refl). Qed.
Lemma E12 : ew E0 12 = getr regs0 12. Proof. exact (Er 12 12%bv eq_refl). Qed.
Lemma E13 : ew E0 13 = getr regs0 13. Proof. exact (Er 13 13%bv eq_refl). Qed.
Lemma E4 : ew E0 4 = getr regs0 4. Proof. exact (Er 4 4%bv eq_refl). Qed.
Lemma EaT : ew E0 32 = w64 T. Proof. reflexivity. Qed.
Lemma EaC : ew E0 33 = w64 (ly_C ly). Proof. reflexivity. Qed.
Lemma EaSB : ew E0 34 = w64 SB. Proof. reflexivity. Qed.
Lemma EaTOP : ew E0 35 = w64 (ly_top ly). Proof. reflexivity. Qed.
Lemma EaLEN : ew E0 36 = w64 LENv. Proof. reflexivity. Qed.
Lemma EaIM : ew E0 37 = w64 IMv. Proof. reflexivity. Qed.
Lemma EaHW : ew E0 38 = w64 HWv. Proof. reflexivity. Qed.
Lemma EaN : ew E0 39 = w64 nn. Proof. reflexivity. Qed.
Lemma EaSHB : ew E0 40 = w64 SHADOW_OFF. Proof. reflexivity. Qed.
Lemma EaSP : ew E0 41 = w64 SPv. Proof. reflexivity. Qed.
Lemma EaN8 : ew E0 42 = w64 N8v. Proof. reflexivity. Qed.
Lemma EaCNT8 : ew E0 43 = w64 CNT8v. Proof. reflexivity. Qed.
Lemma EaB : ew E0 44 = w64 Bv. Proof. reflexivity. Qed.
Lemma EaBB : ew E0 45 = w64 BBv. Proof. reflexivity. Qed.
Lemma EaBC : ew E0 46 = w64 BCv. Proof. reflexivity. Qed.
Lemma EaSLOT : ew E0 47 = w64 SLOTv. Proof. reflexivity. Qed.
Lemma EaQS : ew E0 48 = w64 QSv. Proof. reflexivity. Qed.
Lemma EaQF : ew E0 49 = w64 QFv. Proof. reflexivity. Qed.
Lemma EaQB : ew E0 50 = w64 QBv. Proof. reflexivity. Qed.
Lemma EaJ1 : ew E0 51 = w64 j1. Proof. reflexivity. Qed.
Lemma EaJ2 : ew E0 52 = w64 j2. Proof. reflexivity. Qed.
Lemma EaJ3 : ew E0 53 = w64 j3. Proof. reflexivity. Qed.
Definition AL (k x : Z) : Prop := x mod k = 0.
Definition HB1MASK : Prop := Z.land hb1 127 = 17.
Definition PSTATIC : Prop := forall a, p - 16 <= a < p + N8v ->
~ (ly_stk_lo ly <= a < ly_stk_hi ly) /\ ~ (T <= a < T + kThreadObjSize) /\ ~ (ly_C ly <= a < ly_C ly + 256) /\
~ (ly_NB ly <= a < ly_NB ly + kNodesBlockSize) /\ ~ (ly_SB ly <= a < ly_SB ly + kStoreBlockSize) /\
~ (ly_D ly <= a < ly_D ly + 4096)  .
Definition PBDISJ : Prop := Bv + kBatchBytes <= p - 16 \/ p + N8v <= Bv.
Let m0 := mrestrict (w_H W) mem0.
(* The released REG0's tail; the instance's quarantine fields are based at aINST. *)
Definition TAILG : smem :=
[ flit1 0xabb98 1; flit4 0xabbbc 30; flit8 0xa2000 0x13c9e8; flit8 0x13ca08 0x1e00010000;
flit1 0xaa720 1; flit4 0xaa724 0; flit1 0xaa71c 1;
flit8 0xa2008 0xa86b8; flit8 0xa86e8 0xbe00000000; flits8 0xa8700 [0x1000100000000; 0x101010101000001];
flit8 0xa2010 0xaaeb8; fatom8 0xaaeb8 aSHB;
flit8 0xa2018 0xabba8; flit8 0xa2020 0xabbb0; flit8 0xa2028 0xabba0;
flit8 0xabba0 0x7fffffffffff; flit8 0xabba8 0; flit8 0xabbb0 0;
flit8 0xa2030 0xa3e90; flit8 0xa3e90 0x9b6b8;
flit8 0xa1ff0 0x13a960; flit8 0x13a960 4096;
flit8 0x13c988 0;
ilit8 0x318 0x10000000; ilit8 0x328 0x100000;
flit8 (TFIB_TP - 88) TFIB_TSD; fatom8 TFIB_TSD aC;
YP09.mkRegion (Some aC) 0 160 0 0 [YP09.mkChunk 8 (CVal 4 (SLit 0)); YP09.mkChunk 152 (CVal 8 (SOff aT 0))];
YP09.mkRegion (Some aT) 0 80 0 0 [YP09.mkChunk 0 (CVal 8 (SOff aC 0)); YP09.mkChunk 8 (CVal 8 (SOff aTOP 0));
YP09.mkChunk 16 (CVal 8 (SOff aTOP (- kStackSpan))); YP09.mkChunk 40 (CVal 1 (SLit 0))];
YP09.mkRegion (Some aT) t_qc (t_qc + 32) t_qc (t_qc + 32)
[YP09.mkChunk t_qc (CVal 8 (SOff aQS 0)); YP09.mkChunk (t_qc + 8) (CVal 8 (SOff aQF 0));
YP09.mkChunk (t_qc + 16) (CVal 8 (SOff aB 0)); YP09.mkChunk (t_qc + 24) (CVal 8 (SOff aQB 0))];
YP09.mkRegion (Some aT) t_unwinding (t_unwinding + 1) t_unwinding (t_unwinding + 1) [YP09.mkChunk t_unwinding (CVal 1 (SLit 0))];
YP09.mkRegion (Some aT) (t_stats + 24) (t_stats + 40) (t_stats + 24) (t_stats + 40)
[YP09.mkChunk (t_stats + 24) (CVal 8 (SOff aJ1 0)); YP09.mkChunk (t_stats + 32) (CVal 8 (SOff aJ2 0))];
YP09.mkRegion (Some 10%nat) (-16) (-8) (-16) (-8) [YP09.mkChunk (-16) (CVal 4 (SOff aHW 0)); YP09.mkChunk (-12) (CVal 4 (SOff aN 0))];
YP09.mkRegion (Some 10%nat) 0 8 0 8 [YP09.mkChunk 0 (CVal 8 (SOff aJ3 0))];
YP09.mkRegion (Some aB) 8 24 8 24 [YP09.mkChunk 8 (CVal 8 (SOff aBB 0)); YP09.mkChunk 16 (CVal 8 (SOff aBC 0))];
YP09.mkRegion (Some aSLOT) 0 8 0 8 [] ].
Definition REG0 : smem := R_soG :: R_scrG :: R_slotG :: R_slotG :: TAILG.
Definition FFG : facts := mkFacts (frame_facts ++ tl (f_atoms FF)) (f_conds FF) (f_alias FF).
Definition SS0 : sstate := mkSS A_Deallocate REGS_G REG0 None FFG.
Let H0 := w_H W.
Let cfg0 : config := mkCfg (mkst regsU (w64 A_Deallocate) mem0 (seg_rom tfibsegs)) (with_vm_backing (m_vm_lazy md0) mat0 md0).
(* The internal allocator is initialized: Deallocate runs after the free interceptor's (or realloc's) init. *)
Definition IAL_POST (m : word -> option byte) : Prop :=
let m' := mrestrict (w_H W) m in
val_mem tfibsegs m' TFIB_IAL_FLAG 1 1 /\ val_mem tfibsegs m' (TFIB_IAL_FLAG + 1) 1 0 /\
val_mem tfibsegs m' TFIB_IAL_W 8 4096 /\ val_mem tfibsegs m' (TFIB_IAL_W + 8) 8 (TFIB_IAL_W + 16) /\
(forall a, TFIB_IAL_LO <= a < TFIB_IAL_W \/ TFIB_IAL_W + 16 <= a < TFIB_IAL_HI -> mbyte tfibsegs m' a = Some (Z_to_bv 8 0)).
Record free_hyps : Prop := FreeHyps {
fh_LY : layout_ok ly;
fh_Hp10 : getr regs0 10 = w64 p;
fh_Htp : getr regs0 4 = w64 TFIB_TP;
fh_Hra : YK0s.ret_ok (getr regs0 1);
fh_Hra4096 : 4096 <= bv_unsigned (getr regs0 1);
fh_Hsp : ly_stk_lo ly + DFSTACK <= sp0 /\ ly_bot ly < sp0 /\ sp0 <= ly_stk_hi ly;
fh_Hsp_al : AL 16 sp0;
fh_Htrlen : (1 <= length tr <= 30)%nat;
(* The stack object and the trace buffer lie in the caller's frame, at or above Deallocate's entry sp. *)
fh_Hso : sp0 <= SOv /\ SOv + 16 <= ly_stk_hi ly /\ SOv mod 8 = 0;
fh_Hbp : sp0 <= BPv /\ BPv + 8 * 30 <= ly_stk_hi ly /\ BPv mod 8 = 0;
(* The allocator instance object lies in the image's data between the globals at 0xa3e90 and 0xa86e0. *)
fh_Hinst : 0xa3e98 <= INSTv /\ INSTv + 0xe60 <= 0xa86e0 /\ INSTv mod 8 = 0;
fh_Hp : zone3 (p - 16) (N8v + 16);
fh_IMG : img_cover ly;
fh_Hp_al : AL 16 p;
fh_Hnn : 1 <= nn < 2 ^ 28;
fh_Hhb1 : 0 <= hb1 < 256;
fh_Hhb1m : HB1MASK;
fh_Hp_static : PSTATIC;
fh_Hp_pres : forall a, p - 16 <= a < p + 8 -> apresent (w_H W) mem0 a;
fh_Hsh_pres : forall a, SPv <= a < SPv + CNT8v -> apresent (w_H W) mem0 a;
fh_Hq : qc_list q <> [] /\ (BCv < kBatchSlots) /\ 0 <= QBv /\ QBv + nn <= kQuarantineCacheMax /\ 0 <= BBv /\ BBv + nn < 2 ^ 48 /\ QSv < 2 ^ 48;
fh_Hlastb : rev (qc_list q) = lastb :: tl (rev (qc_list q));
fh_HB : SB <= Bv /\ Bv + kBatchBytes <= SB + kSpaceSize /\ 0 <= QFv < 2 ^ 64;
fh_HB_al : AL 8192 Bv;
fh_HBp : PBDISJ;
fh_HB_pres : forall a, Bv + 8 <= a < Bv + 24 \/ SLOTv <= a < SLOTv + 8 -> apresent (w_H W) mem0 a;
fh_Hjunk : 0 <= j1 < 2 ^ 64 /\ 0 <= j2 < 2 ^ 64 /\ 0 <= j3 < 2 ^ 64;
fh_HIAL : IAL_POST mem0;
fh_SEED : st_ok tfibsegs E0 SS0 (restrict (w_H W) (mkst regsU (w64 A_Deallocate) mem0 (seg_rom tfibsegs)));
fh_PBUF0 : forall i, (i < length tr)%nat -> val_mem tfibsegs (mrestrict (w_H W) mem0) (BPv + 8 * Z.of_nat i) 8 (nth i tr 0)
}.
Hypothesis FH : free_hyps.
Ltac open_FH :=
pose proof (fh_LY FH) as LY;
pose proof (fh_Hp10 FH) as Hp10;
pose proof (fh_Htp FH) as Htp;
pose proof (fh_Hra FH) as Hra;
pose proof (fh_Hra4096 FH) as Hra4096;
pose proof (fh_Hsp FH) as Hsp;
pose proof (fh_Hsp_al FH) as Hsp_al;
pose proof (fh_Htrlen FH) as Htrlen;
pose proof (fh_Hso FH) as Hso;
pose proof (fh_Hbp FH) as Hbp;
pose proof (fh_Hinst FH) as Hinst;
pose proof (fh_Hp FH) as Hp;
pose proof (fh_IMG FH) as IMG;
pose proof (fh_Hp_al FH) as Hp_al;
pose proof (fh_Hnn FH) as Hnn;
pose proof (fh_Hhb1 FH) as Hhb1;
pose proof (fh_Hhb1m FH) as Hhb1m;
pose proof (fh_Hp_static FH) as Hp_static;
pose proof (fh_Hp_pres FH) as Hp_pres;
pose proof (fh_Hsh_pres FH) as Hsh_pres;
pose proof (fh_Hq FH) as Hq;
pose proof (fh_Hlastb FH) as Hlastb;
pose proof (fh_HB FH) as HB;
pose proof (fh_HB_al FH) as HB_al;
pose proof (fh_HBp FH) as HBp;
pose proof (fh_HB_pres FH) as HB_pres;
pose proof (fh_Hjunk FH) as Hjunk;
pose proof (fh_HIAL FH) as HIAL;
pose proof (fh_SEED FH) as SEED;
pose proof (fh_PBUF0 FH) as PBUF0.
Lemma LYB :
zone3 T kThreadObjSize /\ T + kThreadObjSize <= ASAN_CEIL /\ kHighMemBeg <= ly_prim ly /\ ly_prim ly <= SB /\
SB + kSpaceSize + 4096 <= ly_prim ly + kPrimResvSize /\ ly_prim ly + kPrimResvSize <= ASAN_CEIL /\
zone3 (ly_C ly) 256 /\ ly_C ly + 256 <= ASAN_CEIL /\ zone3 (ly_NB ly) kNodesBlockSize /\ ly_NB ly + kNodesBlockSize <= ASAN_CEIL /\
zone3 (ly_SB ly) kStoreBlockSize /\ ly_SB ly + kStoreBlockSize <= ASAN_CEIL /\
ly_stk_lo ly <= ly_bot ly /\ ly_bot ly < ly_top ly /\ ly_top ly <= ly_stk_hi ly /\ ly_stk_hi ly <= kHighMemEnd /\ kHighMemBeg <= ly_stk_lo ly.
Proof.
open_FH.
pose proof (lo_high ly LY) as IP. pose proof (lo_app ly LY) as HA. pose proof (lo_disj ly LY) as HD.
pose proof (lo_space_in ly LY) as HSP. pose proof (lo_top ly LY) as (T1 & T2 & T3 & T4 & T5 & T6 & T7).
pose proof (Forall_nth_f _ _ 2 _ HA eq_refl) as IT. pose proof (Forall_nth_f _ _ 6 _ HA eq_refl) as IC.
pose proof (Forall_nth_f _ _ 4 _ HA eq_refl) as INB. pose proof (Forall_nth_f _ _ 5 _ HA eq_refl) as ISB.
cbn beta in IT, IC, INB, ISB. cbn [fst snd] in IT, IC, INB, ISB.
pose proof (zone3_intro ly T kThreadObjSize IMG ltac:(clear_all; unfold kThreadObjSize; lia) IT (pairwise_ij_f _ _ 2 6 _ _ HD eq_refl eq_refl)) as ZT.
pose proof (zone3_intro ly (ly_C ly) 256 IMG ltac:(clear_all; lia) IC (pairwise_ij_f _ _ 6 2 _ _ HD eq_refl eq_refl)) as ZC.
pose proof (zone3_intro ly (ly_NB ly) kNodesBlockSize IMG ltac:(clear_all; unfold kNodesBlockSize; lia) INB (pairwise_ij_f _ _ 4 4 _ _ HD eq_refl eq_refl)) as ZNB.
pose proof (zone3_intro ly (ly_SB ly) kStoreBlockSize IMG ltac:(clear_all; unfold kStoreBlockSize; lia) ISB (pairwise_ij_f _ _ 5 3 _ _ HD eq_refl eq_refl)) as ZSB.
clear HA HD. unfold in_high in IP. cbn [fst snd] in IP. unfold T, SB in *.
split; [exact ZT|]. split; [clear - ZT; unfold zone3 in ZT; lia|].
split; [clear - IP; unfold zone3, TFIB_IMG_LO, kLowShadowBeg, kHighMemBeg in *; lia|]. split; [clear - HSP; lia|]. split; [clear - HSP; lia|]. split; [clear - IP; lia|].
split; [exact ZC|]. split; [clear - ZC; unfold zone3 in ZC; lia|].
split; [exact ZNB|]. split; [clear - ZNB; unfold zone3 in ZNB; lia|].
split; [exact ZSB|]. split; [clear - ZSB; unfold zone3 in ZSB; lia|].
clear - T1 T2 T3 T4 T5 T6 T7. repeat split; lia.
Qed.
Lemma LYBD : zone3 (ly_D ly) 4096 /\ ly_D ly + 4096 <= ASAN_CEIL /\
(ly_prim ly + kPrimResvSize <= ly_D ly \/ ly_D ly + 4096 <= ly_prim ly) /\
(T + kThreadObjSize <= ly_D ly \/ ly_D ly + 4096 <= T) /\
(ly_D ly + 4096 <= ly_stk_lo ly \/ ly_stk_lo ly + (ly_stk_hi ly - ly_stk_lo ly) <= ly_D ly).
Proof.
open_FH.
pose proof (lo_disj ly LY) as HD.
pose proof (Forall_nth_f _ _ 7 _ (lo_app ly LY) eq_refl) as ID. cbn beta in ID. cbn [fst snd] in ID.
pose proof (zone3_intro ly (ly_D ly) 4096 IMG ltac:(clear_all; lia) ID (pairwise_ij_f _ _ 7 1 _ _ HD eq_refl eq_refl)) as ZD.
unfold static_extents, owned_extents in HD. cbn [pairwise app] in HD.
destruct HD as (DP & _ & DT & _ & _ & _ & _ & DD & _).
do 6 (apply Forall_cons_iff in DP as [_ DP]). apply Forall_cons_iff in DP as [PD _].
do 4 (apply Forall_cons_iff in DT as [_ DT]). apply Forall_cons_iff in DT as [TD _].
apply Forall_cons_iff in DD as [DSTK _].
unfold zdisjoint in *. cbn [fst snd] in *. unfold T.
split; [exact ZD|]. split; [clear - ZD; unfold zone3 in ZD; lia|]. repeat split; assumption.
Qed.
Lemma LYD :
let P := (ly_prim ly, kPrimResvSize) in let Tt := (ly_T ly, kThreadObjSize) in let NB := (ly_NB ly, kNodesBlockSize) in
let SBb := (ly_SB ly, kStoreBlockSize) in let C := (ly_C ly, 256) in let STK := (ly_stk_lo ly, ly_stk_hi ly - ly_stk_lo ly) in
(zdisjoint P Tt /\ zdisjoint P NB /\ zdisjoint P SBb /\ zdisjoint P C /\ zdisjoint P STK) /\
(zdisjoint Tt NB /\ zdisjoint Tt SBb /\ zdisjoint Tt C /\ zdisjoint Tt STK) /\
(zdisjoint NB SBb /\ zdisjoint NB C /\ zdisjoint NB STK) /\ (zdisjoint SBb C /\ zdisjoint SBb STK) /\ zdisjoint C STK.
Proof.
open_FH.
pose proof (lo_disj ly LY) as HD. unfold static_extents, owned_extents in HD. cbn [pairwise app] in HD.
destruct HD as (DP & DQ & DT & DF & DNB & DSB & DC & _).
apply Forall_cons_iff in DP as [_ DP]. apply Forall_cons_iff in DP as [PT DP]. apply Forall_cons_iff in DP as [_ DP].
apply Forall_cons_iff in DP as [PNB DP]. apply Forall_cons_iff in DP as [PSB DP]. apply Forall_cons_iff in DP as [PC DP]. apply Forall_cons_iff in DP as [_ DP]. apply Forall_cons_iff in DP as [PSTK _].
apply Forall_cons_iff in DT as [_ DT]. apply Forall_cons_iff in DT as [TNB DT]. apply Forall_cons_iff in DT as [TSB DT]. apply Forall_cons_iff in DT as [TC DT].
apply Forall_cons_iff in DT as [_ DT]. apply Forall_cons_iff in DT as [TSTK _].
apply Forall_cons_iff in DNB as [NBSB DNB]. apply Forall_cons_iff in DNB as [NBC DNB]. apply Forall_cons_iff in DNB as [_ DNB]. apply Forall_cons_iff in DNB as [NBSTK _].
apply Forall_cons_iff in DSB as [SBC DSB]. apply Forall_cons_iff in DSB as [_ DSB]. apply Forall_cons_iff in DSB as [SBSTK _]. apply Forall_cons_iff in DC as [_ DC]. apply Forall_cons_iff in DC as [CSTK _].
cbn zeta. repeat split; assumption.
Qed.
Lemma iv_vs_stack : forall lo len, zdisjoint (lo, len) (ly_stk_lo ly, ly_stk_hi ly - ly_stk_lo ly) ->
ly_stk_lo ly <= sp0 - DFSTACK -> sp0 <= ly_stk_hi ly -> lo + len <= sp0 - DFSTACK \/ sp0 <= lo.
Proof. open_FH. intros lo len D H1 H2. unfold zdisjoint in D. cbn [fst snd] in D. lia. Qed.
Lemma N8_ge : 8 <= N8v /\ nn <= N8v < nn + 8.
Proof. open_FH. unfold N8v. pose proof (div8_bounds (nn + 7) ltac:(lia)). lia. Qed.
Lemma stack_ivs :
(T + kThreadObjSize <= sp0 - DFSTACK \/ sp0 <= T) /\ (ly_prim ly + kPrimResvSize <= sp0 - DFSTACK \/ sp0 <= ly_prim ly) /\
(ly_C ly + 256 <= sp0 - DFSTACK \/ sp0 <= ly_C ly) /\ (ly_NB ly + kNodesBlockSize <= sp0 - DFSTACK \/ sp0 <= ly_NB ly) /\
(ly_SB ly + kStoreBlockSize <= sp0 - DFSTACK \/ sp0 <= ly_SB ly) /\ (p + N8v <= sp0 - DFSTACK \/ sp0 <= p - 16).
Proof.
open_FH.
pose proof LYB as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & T1 & T2 & T3 & T4 & T5).
pose proof LYD as ((_ & _ & _ & _ & PSTK) & (_ & _ & _ & TSTK) & (_ & _ & NBSTK) & (_ & SBSTK) & CSTK).
destruct Hsp as (S1 & S2 & S3). pose proof N8_ge as [N8p _].
assert (A1 : ly_stk_lo ly <= sp0 - DFSTACK) by lia. assert (A2 : sp0 <= ly_stk_hi ly) by lia.
split; [exact (iv_vs_stack _ _ TSTK A1 A2)|]. split; [exact (iv_vs_stack _ _ PSTK A1 A2)|]. split; [exact (iv_vs_stack _ _ CSTK A1 A2)|].
split; [exact (iv_vs_stack _ _ NBSTK A1 A2)|]. split; [exact (iv_vs_stack _ _ SBSTK A1 A2)|].
clear PSTK TSTK NBSTK SBSTK CSTK. unfold DFSTACK in *.
destruct (Z_lt_le_dec (sp0 - 8192) (p + N8v)); [|left; lia]. destruct (Z_lt_le_dec (p - 16) sp0); [|right; lia]. exfalso.
destruct (Z_lt_le_dec (p - 16) (sp0 - 8192)).
+ destruct (Hp_static (sp0 - 8192)) as [N1 _]; [lia|]. apply N1. lia.
+ destruct (Hp_static (p - 16)) as [N1 _]; [lia|]. apply N1. lia.
Qed.
Lemma derived_ranges :
4096 + 16 <= p /\ p + N8v <= ASAN_CEIL /\
SHADOW_OFF + 514 <= SPv /\ SPv + CNT8v + 1 <= kHighMemBeg /\ SPv = SHADOW_OFF + p / 8 /\ p = 8 * (p / 8) /\
nn <= N8v < nn + 8 /\ 8 <= N8v <= 2 ^ 28 /\ N8v = 8 * CNT8v /\ 1 <= CNT8v <= 2 ^ 25 /\
0xac0c0 <= IMv /\ IMv + 16 <= TFIB_IAL_W /\ IMv = 0xac0c0 + 8 * (p / 2 ^ 32) /\
0 <= HWv < 65536 /\ HWv = 2 + 256 * hb1 /\
T + t_qc + 32 <= T + t_cache /\ SB <= Bv /\ Bv + kBatchBytes <= SB + kSpaceSize /\ SLOTv = Bv + 24 + 8 * BCv /\
0 <= BCv < kBatchSlots /\ Bv + 32 <= SLOTv + 8 <= Bv + kBatchBytes /\ kHighMemBeg <= SB /\ SB + kSpaceSize <= ASAN_CEIL.
Proof.
open_FH.
pose proof LYB as HF. destruct Hp as (P1 & P2 & _). destruct Hq as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7). destruct HB as (B1 & B2 & B4).
pose proof N8_ge as [N8a N8b].
pose proof (div8_bounds p ltac:(lia)) as Dp. pose proof (div8_bounds (nn + 7) ltac:(lia)) as Dn7.
assert (E8 : p mod 8 = 0) by (apply (mod0_factor p 8 2); [lia | exact Hp_al]).
assert (Ep : p = 8 * (p / 8)) by (pose proof (Z.div_mod p 8 ltac:(lia)); lia). clear E8.
pose proof (Z.div_pos p (2 ^ 32) ltac:(lia) ltac:(lia)) as Dq1.
assert (Dq2 : p / 2 ^ 32 < 2 ^ 15) by (apply Z.div_lt_upper_bound; [lia|]; clear - P2 N8a; ceil; unfold ASAN_CEIL in *; lia).
destruct Hhb1 as [Hb1 Hb2].
assert (BCnn : 0 <= BCv) by (unfold BCv; lia).
destruct HF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & HT). clear F1 F7 F9 F11.
ceil; unfold zone3, TFIB_IMG_LO, kLowShadowBeg, SPv, CNT8v, N8v, IMv, HWv, SLOTv, SHADOW_OFF, kHighMemBeg, ASAN_CEIL, kSpaceSize, kPrimResvSize, kBatchBytes, kBatchSlots, t_qc, t_cache, TFIB_IAL_W, kThreadObjSize in *.
repeat split; lia.
Qed.
Lemma derived_align : p mod 16 = 0 /\ p mod 8 = 0 /\ N8v mod 8 = 0 /\ IMv mod 8 = 0 /\ HWv mod 256 = 2 /\ (HWv / 256) mod 4 = 1 /\
sp0 mod 16 = 0 /\ Bv mod 8192 = 0 /\ Bv mod 8 = 0.
Proof.
open_FH.
assert (E8 : p mod 8 = 0) by (apply (mod0_factor p 8 2); [lia | exact Hp_al]).
destruct Hhb1 as [Hb1 Hb2].
assert (Hb3 : hb1 mod 4 = 1).
{ pose proof Hhb1m as M. unfold HB1MASK in M. change 127 with (Z.ones 7) in M. rewrite Z.land_ones in M by lia.
rewrite <- (Z.mod_mod_divide hb1 (2 ^ 7) 4) by (exists 32; reflexivity). rewrite M. reflexivity. }
split; [exact Hp_al|]. split; [exact E8|]. split; [unfold N8v; apply Z_mod_mult|].
split; [unfold IMv; rewrite (Z.mul_comm 8), Z_mod_plus_full; reflexivity|].
split; [unfold HWv; rewrite (Z.mul_comm 256), Z_mod_plus_full; reflexivity|].
split; [unfold HWv; rewrite (Z.mul_comm 256), Z_div_plus_full by lia; replace (2 / 256) with 0 by reflexivity; rewrite Z.add_0_l; exact Hb3|].
split; [exact Hsp_al|]. split; [exact HB_al|].
apply (mod0_factor Bv 8 1024); [lia | exact HB_al].
Qed.
Definition WINT (a : Z) : Prop :=
(T + t_qc <= a < T + t_qc + 32) \/ (T + t_unwinding <= a < T + t_unwinding + 1) \/ (T + t_stats + 24 <= a < T + t_stats + 40).
Definition WINB (a : Z) : Prop := (p - 16 <= a < p - 8) \/ (p <= a < p + 8) \/ (Bv + 8 <= a < Bv + 24) \/ (SLOTv <= a < SLOTv + 8).
Definition WIN (a : Z) : Prop := (sp0 - DFSTACK <= a < sp0) \/ WINT a \/ WINB a.
Definition WSKEL : list (option nat * Z * Z) :=
[(Some 2%nat, - DFSTACK, 0); (Some 32%nat, t_qc, t_qc + 32); (Some 32%nat, t_unwinding, t_unwinding + 1); (Some 32%nat, t_stats + 24, t_stats + 40);
(Some 10%nat, -16, -8); (Some 10%nat, 0, 8); (Some 44%nat, 8, 24); (Some 47%nat, 0, 8)].
Definition win_sub (t u : option nat * Z * Z) : bool :=
obase_eqb (fst (fst t)) (fst (fst u)) && (snd (fst u) <=? snd (fst t)) && (snd t <=? snd u).
Lemma win_sub_sound : forall E a t u, win_sub t u = true ->
base_val E (fst (fst t)) + snd (fst t) <= a < base_val E (fst (fst t)) + snd t ->
base_val E (fst (fst u)) + snd (fst u) <= a < base_val E (fst (fst u)) + snd u.
Proof.
open_FH.
intros E a [[bt lt] ht] [[bu lu] hu] Hs Hr. unfold win_sub in Hs. cbn [fst snd] in *.
apply andb_prop in Hs as [Hs H3]. apply andb_prop in Hs as [H1 H2]. apply Z.leb_le in H2. apply Z.leb_le in H3.
destruct bt as [x|], bu as [y|]; cbn in H1; try discriminate.
- apply Nat.eqb_eq in H1. subst. lia.
- lia.
Qed.
Lemma WSKEL_WIN : forall (E : env) a t,
(forall k, (k < aHAVf)%nat -> ew E k = ew E0 k) -> In t WSKEL ->
base_val E (fst (fst t)) + snd (fst t) <= a < base_val E (fst (fst t)) + snd t -> WIN a.
Proof.
open_FH.
intros E a t HE Hin Hr. pose proof derived_ranges as DR. pose proof LYB as HF.
unfold WSKEL in Hin. cbn [In] in Hin. unfold WIN, WINT, WINB.
ceil; unfold zone3, TFIB_IMG_LO, kLowShadowBeg, kHighMemBeg, ASAN_CEIL, t_qc, t_cache, t_unwinding, t_stats, kThreadObjSize, aHAVf, kBatchBytes, kSpaceSize in *.
repeat match type of Hin with _ \/ _ => destruct Hin as [<-|Hin] | False => destruct Hin end;
cbn [fst snd base_val] in Hr; rewrite HE in Hr by (cbv; lia);
rewrite ?E2, ?E10, ?Hp10, ?EaT, ?EaB, ?EaSLOT in Hr; unfold w64 in Hr; rewrite ?unsigned_lit_small in Hr by lia;
unfold sp0 in *; lia.
Qed.
Lemma windows_WIN : forall (E : env) rs a,
(forall k, (k < aHAVf)%nat -> ew E k = ew E0 k) ->
forallb (fun t => existsb (win_sub t) WSKEL || (snd t <=? snd (fst t))) (windows rs) = true ->
in_wrange E rs a -> WIN a.
Proof.
open_FH.
intros E rs a HE Hb Hw. destruct (in_wrange_windows E rs a Hw) as (b & lo & hi & Hin & Hr).
pose proof (proj1 (forallb_forall _ _) Hb _ Hin) as Ht. cbn beta in Ht. apply Bool.orb_prop in Ht as [Ht|Ht].
- apply existsb_exists in Ht as (u & Hinu & Hsub).
exact (WSKEL_WIN E a u HE Hinu (win_sub_sound E a _ u Hsub Hr)).
- cbn [fst snd] in Ht. apply Z.leb_le in Ht. lia.
Qed.
Lemma frame_WIN : forall (E : env) rs (m m' : word -> option byte),
(forall k, (k < aHAVf)%nat -> ew E k = ew E0 k) ->
forallb (fun t => existsb (win_sub t) WSKEL || (snd t <=? snd (fst t))) (windows rs) = true ->
frame_of E rs m m' -> forall x : word, ~ WIN (bv_unsigned x) -> m' x = m x.
Proof. open_FH. intros E rs m m' HE Hb HF x Hx. apply HF. intros Hw. apply Hx. exact (windows_WIN E rs _ HE Hb Hw). Qed.
Lemma WIN_zone : forall a, WIN a -> ~ (TFIB_IMG_LO <= a < TFIB_IMG_END) /\ ~ (kLowShadowBeg <= a < kHighMemBeg) /\ 0 <= a < 2 ^ 64.
Proof.
open_FH.
intros a Hw. pose proof derived_ranges as DR. pose proof LYB as (F1 & F2 & F3 & F4 & F5 & F6 & HF). destruct Hsp as (S1 & S2 & S3).
pose proof Hp as ZP. pose proof N8_ge as [N8a N8b].
unfold WIN, WINT, WINB in Hw. destruct Hw as [Hs | [Ht | Hb]].
- clear - Hs S1 S2 S3 HF. ceil; unfold zone3, kHighMemBeg, kHighMemEnd, ASAN_CEIL, DFSTACK, TFIB_IMG_LO, TFIB_IMG_END, kLowShadowBeg in *. lia.
- clear - Ht F1. ceil; unfold zone3, zone3cases, kHighMemBeg, ASAN_CEIL, t_qc, t_unwinding, t_stats, kThreadObjSize, TFIB_IMG_LO, TFIB_IMG_END, kLowShadowBeg in *. lia.
- destruct Hb as [H1 | [H2 | Hb]].
+ clear - H1 ZP N8a. ceil; unfold zone3, zone3cases, kHighMemBeg, ASAN_CEIL, TFIB_IMG_LO, TFIB_IMG_END, kLowShadowBeg in *. lia.
+ clear - H2 ZP N8a. ceil; unfold zone3, zone3cases, kHighMemBeg, ASAN_CEIL, TFIB_IMG_LO, TFIB_IMG_END, kLowShadowBeg in *. lia.
+ clear - Hb DR F3 F4 F5 F6. ceil; unfold zone3, kHighMemBeg, ASAN_CEIL, kSpaceSize, kPrimResvSize, kBatchBytes, TFIB_IMG_LO, TFIB_IMG_END, kLowShadowBeg in *. lia.
Qed.
Lemma WIN_off : forall a, WIN a -> off_img a.
Proof. intros a Hw. destruct (WIN_zone a Hw) as (A & B & C). unfold off_img. clear - A B C. unfold zone3, kLowShadowBeg, TFIB_IMG_LO, TFIB_IMG_END in *. lia. Qed.
Lemma WIN_not_high : forall a, sp0 <= a < ly_top ly -> ~ WIN a.
Proof.
open_FH.
intros a Ha Hw. pose proof derived_ranges as DR. pose proof LYB as HF. destruct Hsp as (S1 & S2 & S3). pose proof N8_ge as [N8a N8b].
destruct Hw as [Hs | [Ht | Hb]].
- unfold DFSTACK in *. lia.
- pose proof LYD as (_ & (_ & _ & _ & TSTK) & _ & _ & _). unfold zdisjoint in TSTK. cbn [fst snd] in TSTK.
unfold WINT in Ht. unfold kThreadObjSize, DFSTACK, t_qc, t_unwinding, t_stats in *. lia.
- destruct Hb as [H1 | [H2 | Hb]].
+ destruct (Hp_static a) as [N1 _]; [lia|]. apply N1. unfold DFSTACK in *. lia.
+ destruct (Hp_static a) as [N1 _]; [lia|]. apply N1. unfold DFSTACK in *. lia.
+ pose proof LYD as ((_ & _ & _ & _ & PSTK) & _ & _ & _ & _). unfold zdisjoint in PSTK. cbn [fst snd] in PSTK.
unfold kPrimResvSize, kSpaceSize, kBatchBytes, DFSTACK in *. lia.
Qed.
Lemma all_disjoint_of_forall : forall (E : env) r rs,
(forall r', In r' rs -> extent_disjoint E r r') -> all_disjoint E r rs.
Proof. open_FH. intros E r rs H. induction rs as [|r' rs IH]; cbn; [exact I|]. split; [apply H; left; reflexivity | apply IH; intros x Hx; apply H; right; exact Hx]. Qed.
Lemma kept_of_frame : forall (E : env) (m m1 : word -> option byte) (X : Z -> Prop) r,
(forall x : word, ~ X (bv_unsigned x) -> m1 x = m x) ->
(forall a, apresent (w_H W) m a -> apresent (w_H W) m1 a) ->
(forall a, base_val E (YP09.r_base r) + YP09.r_lo r <= a < base_val E (YP09.r_base r) + YP09.r_hi r ->
~ X a /\ 0 <= a < 2 ^ 64) ->
(forall a, base_val E (YP09.r_base r) + YP09.r_wlo r <= a < base_val E (YP09.r_base r) + YP09.r_whi r ->
(0 <= a < TFIB_IMG_LO) \/ (TFIB_IMG_END <= a < 2 ^ 64)) ->
region_kept tfibsegs E (mrestrict (w_H W) m) (mrestrict (w_H W) m1) r.
Proof.
open_FH.
intros E m m1 X r Hfr Hpr Hext Hwin. split.
- intros a Ha. destruct (Hext a Ha) as [Hno Hr]. apply mbyte_mrestrict_same. apply Hfr. rewrite unsigned_lit_small by lia. exact Hno.
- intros a Ha Hw. pose proof (Hwin a Ha : off_img a) as Hh. apply apresent_writable_off; [exact Hh|]. apply Hpr. apply writable_off_apresent; [exact Hh | exact Hw].
Qed.
Lemma pres_off_of_frame : forall (m m1 : word -> option byte) (X : Z -> Prop),
(forall x : word, ~ X (bv_unsigned x) -> m1 x = m x) ->
(forall a, X a -> TFIB_IMG_LO <= a) ->
(forall a, TFIB_IMG_END <= a < 2 ^ 64 -> apresent (w_H W) m a -> apresent (w_H W) m1 a) ->
forall a, off_img a -> apresent (w_H W) m a -> apresent (w_H W) m1 a.
Proof.
set (Hd := w_H W). clearbody Hd. clear_all.
intros m m1 X Hfr HX Hpr a [Hlo|Hhi] Hp; [|exact (Hpr a Hhi Hp)].
destruct Hp as [Hh [b Hb]]. split; [exact Hh|]. exists b. rewrite <- Hb. apply Hfr.
rewrite unsigned_lit_small by (unfold TFIB_IMG_LO in Hlo; lia). intros HXa. pose proof (HX _ HXa). lia.
Qed.
Lemma kept_of_frame_hi : forall (E : env) (m m1 : word -> option byte) (X : Z -> Prop) r,
(forall x : word, ~ X (bv_unsigned x) -> m1 x = m x) ->
(forall a, off_img a -> apresent (w_H W) m a -> apresent (w_H W) m1 a) ->
(forall a, base_val E (YP09.r_base r) + YP09.r_lo r <= a < base_val E (YP09.r_base r) + YP09.r_hi r ->
~ X a /\ 0 <= a < 2 ^ 64) ->
(forall a, base_val E (YP09.r_base r) + YP09.r_wlo r <= a < base_val E (YP09.r_base r) + YP09.r_whi r ->
(0 <= a < TFIB_IMG_LO) \/ (TFIB_IMG_END <= a < 2 ^ 64)) ->
region_kept tfibsegs E (mrestrict (w_H W) m) (mrestrict (w_H W) m1) r.
Proof.
open_FH.
intros E m m1 X r Hfr Hpr Hext Hwin. split.
- intros a Ha. destruct (Hext a Ha) as [Hno Hr]. apply mbyte_mrestrict_same. apply Hfr. rewrite unsigned_lit_small by lia. exact Hno.
- intros a Ha Hw. pose proof (Hwin a Ha : off_img a) as Hh. apply apresent_writable_off; [exact Hh|]. apply Hpr; [exact Hh|]. apply writable_off_apresent; [exact Hh | exact Hw].
Qed.
Lemma kept_of_vframe : forall (E : env) (m m1 : word -> option byte) (X : Z -> Prop) r,
(forall a, ~ X a -> 0 <= a < 2 ^ 64 -> mbyte tfibsegs (mrestrict (w_H W) m1) a = mbyte tfibsegs (mrestrict (w_H W) m) a) ->
(forall a, apresent (w_H W) m a -> apresent (w_H W) m1 a) ->
(forall a, base_val E (YP09.r_base r) + YP09.r_lo r <= a < base_val E (YP09.r_base r) + YP09.r_hi r ->
~ X a /\ 0 <= a < 2 ^ 64) ->
(forall a, base_val E (YP09.r_base r) + YP09.r_wlo r <= a < base_val E (YP09.r_base r) + YP09.r_whi r ->
(0 <= a < TFIB_IMG_LO) \/ (TFIB_IMG_END <= a < 2 ^ 64)) ->
region_kept tfibsegs E (mrestrict (w_H W) m) (mrestrict (w_H W) m1) r.
Proof.
open_FH.
intros E m m1 X r Hfr Hpr Hext Hwin. split.
- intros a Ha. destruct (Hext a Ha) as [Hno Hr]. apply Hfr; [exact Hno | exact Hr].
- intros a Ha Hw. pose proof (Hwin a Ha : off_img a) as Hh. apply apresent_writable_off; [exact Hh|]. apply Hpr. apply writable_off_apresent; [exact Hh | exact Hw].
Qed.
Lemma off_T : forall a, T <= a < T + kThreadObjSize -> off_img a.
Proof. intros a Ha. exact (zone3_off_img _ _ a (proj1 LYB) Ha). Qed.
Lemma off_C : forall a, ly_C ly <= a < ly_C ly + 256 -> off_img a.
Proof. intros a Ha. pose proof LYB as (_ & _ & _ & _ & _ & _ & F7 & _). exact (zone3_off_img _ _ a F7 Ha). Qed.
Lemma off_NB : forall a, ly_NB ly <= a < ly_NB ly + kNodesBlockSize -> off_img a.
Proof. intros a Ha. pose proof LYB as (_ & _ & _ & _ & _ & _ & _ & _ & F9 & _). exact (zone3_off_img _ _ a F9 Ha). Qed.
Lemma off_SB : forall a, ly_SB ly <= a < ly_SB ly + kStoreBlockSize -> off_img a.
Proof. intros a Ha. pose proof LYB as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F11 & _). exact (zone3_off_img _ _ a F11 Ha). Qed.
Lemma off_P : forall a, p - 16 <= a < p + N8v -> off_img a.
Proof. open_FH. intros a Ha. exact (zone3_off_img _ _ a Hp ltac:(clear - Ha; lia)). Qed.
Lemma off_P8 : forall a, p - 16 <= a < p + 8 -> off_img a.
Proof. intros a Ha. pose proof N8_ge as [N8a _]. apply off_P. clear - Ha N8a. lia. Qed.
Ltac off_by tac :=
first [ apply off_T; match goal with H : _ <= _ < _, D : _ /\ _ + 2 ^ 16 <= _ /\ _ mod 16 = 0 /\ _ |- _ => clear - D H
end; unfold kThreadObjSize; lia
| apply off_img_high; tac
| apply off_T; unfold kThreadObjSize; tac
| apply off_C; tac
| apply off_P8; tac
| apply off_P; tac
| apply off_NB; unfold kNodesBlockSize; tac
| apply off_SB; unfold kStoreBlockSize; tac
| unfold off_img; unfold TFIB_IMG_LO; unfold TFIB_IMG_END; tac ].
Lemma p_ivs :
(p + 8 <= T \/ T + kThreadObjSize <= p - 16) /\ (p + 8 <= ly_C ly \/ ly_C ly + 256 <= p - 16) /\
(p + 8 <= ly_NB ly \/ ly_NB ly + kNodesBlockSize <= p - 16) /\ (p + 8 <= ly_SB ly \/ ly_SB ly + kStoreBlockSize <= p - 16).
Proof.
open_FH.
pose proof N8_ge as [N8a _].
assert (G : forall lo len, 0 < len -> (forall a, p - 16 <= a < p + N8v -> ~ (lo <= a < lo + len)) -> p + 8 <= lo \/ lo + len <= p - 16).
{ intros lo len Hlen Hn. destruct (Z_lt_le_dec lo (p + 8)); [|left; lia]. destruct (Z_lt_le_dec (p - 16) (lo + len)); [|right; lia]. exfalso.
destruct (Z_lt_le_dec lo (p - 16)).
- apply (Hn (p - 16)); lia.
- apply (Hn lo); lia. }
split; [|split; [|split]]; (apply G; [cbv; reflexivity|]); intros a Ha; pose proof (Hp_static a Ha) as X; tauto.
Qed.
Definition SKEL_TAIL : list (option nat * Z * Z * Z * Z) := skeleton TAILG.
Definition DZONE (a : Z) : Prop :=
(0x17cd88 <= a < 0x5cd510) \/ (ly_NB ly <= a < ly_NB ly + kNodesBlockSize) \/ (ly_SB ly <= a < ly_SB ly + kStoreBlockSize).
Definition IZONE (a : Z) : Prop := (TFIB_IAL_LO <= a < TFIB_IAL_HI) \/ (TFIB_IAL_FLAG <= a < TFIB_IAL_FLAG + 4).
Definition RFACTS (lo hi wlo whi : Z) : Prop :=
(hi <= sp0 - DFSTACK \/ sp0 <= lo) /\ 0 <= lo /\ hi <= 2 ^ 64 /\
(whi <= wlo \/ (TFIB_IMG_END <= wlo /\ whi <= 2 ^ 64) \/ (0 <= wlo /\ whi <= TFIB_IMG_LO)) /\
((hi <= TFIB_IAL_LO \/ TFIB_IAL_HI <= lo) /\ (hi <= TFIB_IAL_FLAG \/ TFIB_IAL_FLAG + 4 <= lo)) /\
((hi <= 0x17cd88 \/ 0x5cd510 <= lo) /\ (hi <= ly_NB ly \/ ly_NB ly + kNodesBlockSize <= lo) /\ (hi <= ly_SB ly \/ ly_SB ly + kStoreBlockSize <= lo)) /\
(hi <= SPv \/ SPv + CNT8v <= lo).
Lemma zone_lit : forall lo hi wlo whi,
TFIB_IMG_LO <= lo -> hi <= TFIB_IMG_END -> (hi <= TFIB_IAL_LO \/ TFIB_IAL_HI <= lo) -> (hi <= TFIB_IAL_FLAG \/ TFIB_IAL_FLAG + 4 <= lo) ->
(hi <= 0x17cd88 \/ 0x5cd510 <= lo) -> whi <= wlo -> RFACTS lo hi wlo whi.
Proof.
open_FH. intros lo hi wlo whi Hz0 Hz1 Hz2 Hz3 Hz4 Hz5. pose proof derived_ranges as DR.
pose proof LYB as (_ & _ & _ & _ & _ & _ & _ & _ & F9 & _ & F11 & _ & T1 & T2 & T3 & T4 & T5). destruct Hsp as (S1 & S2 & S3).
unfold RFACTS. clear - Hz0 Hz1 Hz2 Hz3 Hz4 Hz5 DR F9 F11 T1 T5 S1. numconst. unfold sp0 in *. lia.
Qed.
Lemma zone_T : forall lo hi wlo whi,
T <= lo -> hi <= T + kThreadObjSize -> (whi <= wlo \/ (T <= wlo /\ whi <= T + kThreadObjSize)) -> RFACTS lo hi wlo whi.
Proof.
open_FH. intros lo hi wlo whi Hz0 Hz1 Hz2. pose proof derived_ranges as DR. pose proof LYB as (F1 & _).
pose proof stack_ivs as (IT & _). pose proof LYD as (_ & (DTNB & DTSB & _) & _).
unfold zdisjoint in DTNB, DTSB. cbn [fst snd] in DTNB, DTSB.
unfold RFACTS. clear - Hz0 Hz1 Hz2 DR F1 IT DTNB DTSB. numconst. unfold T, sp0 in *. lia.
Qed.
Lemma zone_C : forall lo hi wlo whi,
ly_C ly <= lo -> hi <= ly_C ly + 256 -> (whi <= wlo \/ (ly_C ly <= wlo /\ whi <= ly_C ly + 256)) -> RFACTS lo hi wlo whi.
Proof.
open_FH. intros lo hi wlo whi Hz0 Hz1 Hz2. pose proof derived_ranges as DR. pose proof LYB as (_ & _ & _ & _ & _ & _ & F7 & _).
pose proof stack_ivs as (_ & _ & IC & _). pose proof LYD as (_ & _ & (_ & NBC & _) & (SBC & _) & _).
unfold zdisjoint in NBC, SBC. cbn [fst snd] in NBC, SBC.
unfold RFACTS. clear - Hz0 Hz1 Hz2 DR F7 IC NBC SBC. numconst. unfold sp0 in *. lia.
Qed.
Lemma zone_P : forall lo hi wlo whi,
p - 16 <= lo -> hi <= p + 8 -> (whi <= wlo \/ (p - 16 <= wlo /\ whi <= p + 8)) -> RFACTS lo hi wlo whi.
Proof.
open_FH. intros lo hi wlo whi Hz0 Hz1 Hz2. pose proof derived_ranges as DR. pose proof Hp as ZP. pose proof N8_ge as [N8a N8b].
pose proof stack_ivs as (_ & _ & _ & _ & _ & IPP). pose proof p_ivs as (_ & _ & PNB & PSB).
unfold RFACTS. clear - Hz0 Hz1 Hz2 DR ZP N8a N8b IPP PNB PSB. numconst. unfold sp0 in *. lia.
Qed.
Lemma zone_B : forall lo hi wlo whi,
SB <= lo -> hi <= SB + kSpaceSize -> (whi <= wlo \/ (SB <= wlo /\ whi <= SB + kSpaceSize)) -> RFACTS lo hi wlo whi.
Proof.
open_FH. intros lo hi wlo whi Hz0 Hz1 Hz2. pose proof derived_ranges as DR.
pose proof LYB as (_ & _ & F3 & F4 & F5 & F6 & _ & _ & F9 & _ & F11 & _).
pose proof stack_ivs as (_ & IP & _). pose proof LYD as ((_ & DPNB & DPSB & _) & _).
unfold zdisjoint in DPNB, DPSB. cbn [fst snd] in DPNB, DPSB.
unfold RFACTS. clear - Hz0 Hz1 Hz2 DR F3 F4 F5 F6 F9 F11 IP DPNB DPSB. numconst. unfold SB, sp0 in *. lia.
Qed.
Lemma tail_facts : forall (E : env) r,
(forall k, (k < aHAVf)%nat -> ew E k = ew E0 k) -> In (skel r) SKEL_TAIL ->
let b := base_val E (YP09.r_base r) in
(b + YP09.r_hi r <= sp0 - DFSTACK \/ sp0 <= b + YP09.r_lo r) /\ 0 <= b + YP09.r_lo r /\ b + YP09.r_hi r <= 2 ^ 64 /\
(YP09.r_whi r <= YP09.r_wlo r \/ (TFIB_IMG_END <= b + YP09.r_wlo r /\ b + YP09.r_whi r <= 2 ^ 64) \/ (0 <= b + YP09.r_wlo r /\ b + YP09.r_whi r <= TFIB_IMG_LO)) /\
((b + YP09.r_hi r <= TFIB_IAL_LO \/ TFIB_IAL_HI <= b + YP09.r_lo r) /\ (b + YP09.r_hi r <= TFIB_IAL_FLAG \/ TFIB_IAL_FLAG + 4 <= b + YP09.r_lo r)) /\
((b + YP09.r_hi r <= 0x17cd88 \/ 0x5cd510 <= b + YP09.r_lo r) /\
(b + YP09.r_hi r <= ly_NB ly \/ ly_NB ly + kNodesBlockSize <= b + YP09.r_lo r) /\
(b + YP09.r_hi r <= ly_SB ly \/ ly_SB ly + kStoreBlockSize <= b + YP09.r_lo r)) /\
(b + YP09.r_hi r <= SPv \/ SPv + CNT8v <= b + YP09.r_lo r).
Proof.
open_FH.
intros E r HE Hin. pose proof derived_ranges as DR. pose proof LYB as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & LB).
destruct r as [bs lo hi wlo whi cs]. unfold skel in Hin. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi] in *.
let sk := eval vm_compute in SKEL_TAIL in change SKEL_TAIL with sk in Hin. cbn [In] in Hin.
repeat match type of Hin with _ \/ _ => destruct Hin as [Hin|Hin]; [injection Hin as <- <- <- <- <-|] | False => destruct Hin end.
all: cbn [base_val].
all: rewrite ?HE by (clear - HE; cbv; lia); rewrite ?E2, ?E11, ?E10, ?Hp10, ?EaT, ?EaC, ?EaSHB, ?EaB, ?EaSLOT; unfold w64;
rewrite ?unsigned_lit_small by (clear - DR F1 F7; numconst; unfold T in *; lia).
all: lazymatch goal with |- (?b + ?hi' <= ?s \/ ?s' <= ?b' + ?lo') /\ ?B /\ ?C /\ (?whi' <= ?wlo' \/ ?D) /\ ?R =>
enough (RF : (b + hi' <= s \/ s' <= b' + lo') /\ B /\ C /\ (b + whi' <= b + wlo' \/ D) /\ R)
by (clear - RF; destruct RF as (X1 & X2 & X3 & X4 & X5); refine (conj X1 (conj X2 (conj X3 (conj _ X5)))); clear - X4; unfold TFIB_IMG_LO, TFIB_IMG_END in *; lia) end.
all: first [ apply zone_lit; clear - DR Hinst; unfold INSTv in *; numconst; unfold TFIB_TSD, TFIB_TP; lia
| apply zone_T; clear - DR F1 F2; numconst; unfold T in *; lia
| apply zone_C; clear - DR F7 F8; numconst; lia
| apply zone_P; clear - DR; numconst; lia
| apply zone_B; clear - DR; numconst; unfold SB in *; lia ].
Qed.
Definition MEQ (m : word -> option byte) : Prop := forall x : word, ~ WIN (bv_unsigned x) -> ~ IZONE (bv_unsigned x) -> m x = mem0 x.
Definition MEQI (m : word -> option byte) : Prop := MEQ m /\ IAL_POST m.
Lemma MEQI_frame : forall (E : env) rs (m m' : word -> option byte),
(forall k, (k < aHAVf)%nat -> ew E k = ew E0 k) ->
forallb (fun t => existsb (win_sub t) WSKEL || (snd t <=? snd (fst t))) (windows rs) = true ->
frame_of E rs m m' -> MEQI m -> MEQI m'.
Proof.
open_FH. intros E rs m m' HE Hb HF [M I].
assert (LOWEQ : forall a, IZONE a -> m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
{ intros a Ha. apply HF. intros Hw.
unfold IZONE in Ha. unfold TFIB_IAL_LO, TFIB_IAL_HI, TFIB_IAL_FLAG in Ha.
pose proof (WIN_zone _ (windows_WIN E rs _ HE Hb Hw)) as (Hh & _). rewrite unsigned_lit_small in Hh by lia.
apply Hh. unfold zone3, kLowShadowBeg, TFIB_IMG_LO, TFIB_IMG_END. lia. }
split.
- intros x Hx Hz. rewrite <- (M x Hx Hz). apply HF. intros Hw. apply Hx. exact (windows_WIN E rs _ HE Hb Hw).
- destruct I as (I1 & I2 & I3 & I4 & I5). unfold IAL_POST.
assert (V : forall a (n : nat) v, (forall k, (k < n)%nat -> IZONE (a + Z.of_nat k)) ->
val_mem tfibsegs (mrestrict (w_H W) m) a n v -> val_mem tfibsegs (mrestrict (w_H W) m') a n v).
{ intros a n v Hz Hv. eapply val_mem_frame; [|exact Hv]. intros k Hk. apply LOWEQ, Hz, Hk. }
unfold IZONE, TFIB_IAL_LO, TFIB_IAL_HI, TFIB_IAL_FLAG, TFIB_IAL_W in *.
split; [apply V; [intros k Hk; lia | exact I1]|]. split; [apply V; [intros k Hk; lia | exact I2]|].
split; [apply V; [intros k Hk; lia | exact I3]|]. split; [apply V; [intros k Hk; lia | exact I4]|].
intros a Ha. rewrite (mbyte_mrestrict_same (w_H W) m m' a) by (apply LOWEQ; lia). apply I5. exact Ha.
Qed.
(* Deallocate's writes on the stack lie below its entry sp; the second disjunct is empty (it kept the free
   interceptor's top-of-frame window) so that the shape of WIN2 is the released one. *)
Definition WIN2 (a : Z) : Prop := (sp0 - DFSTACK <= a < sp0) \/ (sp0 <= a < sp0) \/ WINT a \/ WINB a.
Lemma WIN2_WIN : forall a, WIN2 a -> WIN a.
Proof. intros a H. unfold WIN2, WIN in *. unfold DFSTACK in *. decompose [or] H; [left; lia | left; lia | tauto | tauto]. Qed.
Definition WSKEL2 : list (option nat * Z * Z) :=
[(Some 2%nat, - DFSTACK, 0); (Some 2%nat, 0, 0); (Some 32%nat, t_qc, t_qc + 32); (Some 32%nat, t_unwinding, t_unwinding + 1);
(Some 32%nat, t_stats + 24, t_stats + 40); (Some 10%nat, -16, -8); (Some 10%nat, 0, 8); (Some 44%nat, 8, 24); (Some 47%nat, 0, 8)].
Lemma WSKEL2_WIN2 : forall (E : env) a t,
(forall k, (k < aHAVf)%nat -> ew E k = ew E0 k) -> In t WSKEL2 ->
base_val E (fst (fst t)) + snd (fst t) <= a < base_val E (fst (fst t)) + snd t -> WIN2 a.
Proof.
open_FH. intros E a t HE Hin Hr. pose proof derived_ranges as DR. pose proof LYB as HF.
unfold WSKEL2 in Hin. cbn [In] in Hin. unfold WIN2, WINT, WINB.
ceil; unfold zone3, TFIB_IMG_LO, kLowShadowBeg, kHighMemBeg, ASAN_CEIL, t_qc, t_cache, t_unwinding, t_stats, kThreadObjSize, aHAVf, kBatchBytes, kSpaceSize in *.
repeat match type of Hin with _ \/ _ => destruct Hin as [<-|Hin] | False => destruct Hin end;
cbn [fst snd base_val] in Hr; rewrite HE in Hr by (cbv; lia);
rewrite ?E2, ?E10, ?Hp10, ?EaT, ?EaB, ?EaSLOT in Hr; unfold w64 in Hr; rewrite ?unsigned_lit_small in Hr by lia;
unfold sp0 in *; lia.
Qed.
Lemma windows_WIN2 : forall (E : env) rs a,
(forall k, (k < aHAVf)%nat -> ew E k = ew E0 k) ->
forallb (fun t => existsb (win_sub t) WSKEL2 || (snd t <=? snd (fst t))) (windows rs) = true ->
in_wrange E rs a -> WIN2 a.
Proof.
open_FH. intros E rs a HE Hb Hw. destruct (in_wrange_windows E rs a Hw) as (b & lo & hi & Hin & Hr).
pose proof (proj1 (forallb_forall _ _) Hb _ Hin) as Ht. cbn beta in Ht. apply Bool.orb_prop in Ht as [Ht|Ht].
- apply existsb_exists in Ht as (u & Hinu & Hsub).
exact (WSKEL2_WIN2 E a u HE Hinu (win_sub_sound E a _ u Hsub Hr)).
- cbn [fst snd] in Ht. apply Z.leb_le in Ht. lia.
Qed.
(* The caller's stack object and trace buffer are not written. *)
Definition OBJQ (mref m : word -> option byte) : Prop :=
forall x : word, SOv <= bv_unsigned x < SOv + 16 \/ BPv <= bv_unsigned x < BPv + 8 * 30 -> m x = mref x.
Definition MEQJ (mref m : word -> option byte) : Prop := MEQI m /\ OBJQ mref m.
Lemma MEQJ_frame : forall (E : env) rs (mref m m' : word -> option byte),
(forall k, (k < aHAVf)%nat -> ew E k = ew E0 k) ->
forallb (fun t => existsb (win_sub t) WSKEL2 || (snd t <=? snd (fst t))) (windows rs) = true ->
frame_of E rs m m' -> MEQJ mref m -> MEQJ mref m'.
Proof.
open_FH. intros E rs mref m m' HE Hb HF [[M I] O].
assert (LOWEQ : forall a, IZONE a -> m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
{ intros a Ha. apply HF. intros Hw.
unfold IZONE in Ha. unfold TFIB_IAL_LO, TFIB_IAL_HI, TFIB_IAL_FLAG in Ha.
pose proof (WIN_zone _ (WIN2_WIN _ (windows_WIN2 E rs _ HE Hb Hw))) as (Hh & _). rewrite unsigned_lit_small in Hh by lia.
apply Hh. unfold zone3, kLowShadowBeg, TFIB_IMG_LO, TFIB_IMG_END. lia. }
split; [split|].
- intros x Hx Hz. rewrite <- (M x Hx Hz). apply HF. intros Hw. apply Hx. exact (WIN2_WIN _ (windows_WIN2 E rs _ HE Hb Hw)).
- destruct I as (I1 & I2 & I3 & I4 & I5). unfold IAL_POST.
assert (V : forall a (n : nat) v, (forall k, (k < n)%nat -> IZONE (a + Z.of_nat k)) ->
val_mem tfibsegs (mrestrict (w_H W) m) a n v -> val_mem tfibsegs (mrestrict (w_H W) m') a n v).
{ intros a n v Hz Hv. eapply val_mem_frame; [|exact Hv]. intros k Hk. apply LOWEQ, Hz, Hk. }
unfold IZONE, TFIB_IAL_LO, TFIB_IAL_HI, TFIB_IAL_FLAG, TFIB_IAL_W in *.
split; [apply V; [intros k Hk; lia | exact I1]|]. split; [apply V; [intros k Hk; lia | exact I2]|].
split; [apply V; [intros k Hk; lia | exact I3]|]. split; [apply V; [intros k Hk; lia | exact I4]|].
intros a Ha. rewrite (mbyte_mrestrict_same (w_H W) m m' a) by (apply LOWEQ; lia). apply I5. exact Ha.
- intros x Hx. rewrite <- (O x Hx). apply HF. intros Hw. pose proof (windows_WIN2 E rs _ HE Hb Hw) as H2.
pose proof derived_ranges as DR. pose proof LYB as LB. pose proof N8_ge as [N8a _].
pose proof LYD as ((_ & _ & _ & _ & PSTK) & (_ & _ & _ & TSTK) & _). unfold zdisjoint in PSTK, TSTK. cbn [fst snd] in PSTK, TSTK.
destruct Hsp as (S1 & S2 & S3). destruct Hso as (O1 & O2 & O3). destruct Hbp as (B1 & B2 & B3).
assert (XS : ly_stk_lo ly <= bv_unsigned x < ly_stk_hi ly) by (unfold sp0, SOv, BPv, DFSTACK in *; lia).
assert (XP : ~ (p - 16 <= bv_unsigned x < p + N8v)) by (intros XP; destruct (Hp_static _ XP) as [N _]; exact (N XS)).
unfold WIN2, WINT, WINB in H2.
ceil; unfold zone3, TFIB_IMG_LO, kLowShadowBeg, kHighMemBeg, ASAN_CEIL, t_qc, t_cache, t_unwinding, t_stats, kThreadObjSize, kBatchBytes, kSpaceSize, kPrimResvSize, DFSTACK in *. unfold sp0, SOv, BPv, T in *. lia.
Qed.
Lemma memset_stretch : forall (k : nat) (E : env) ss ms md (d len retpc : Z) (Q : world tfibsegs -> config -> Prop),
st_ok tfibsegs E ss (restrict (w_H W) ms) -> ss_resv ss = None -> ss_pc ss = tfib_A_musl_memset ->
ss_atoms_lt k ss = true -> no_cdata (ss_mem ss) = true ->
getr (ms_regs ms) 10 = Z_to_bv 64 d -> getr (ms_regs ms) 12 = Z_to_bv 64 len -> getr (ms_regs ms) 1 = Z_to_bv 64 retpc ->
0 <= len -> TFIB_IMG_END <= d -> d + len < 2 ^ 64 -> retpc mod 4 = 0 -> 0 <= retpc < 2 ^ 64 ->
(forall a, d <= a < d + len -> apresent (w_H W) (ms_mem ms) a) ->
(forall r, In r (ss_mem ss) -> base_val E (YP09.r_base r) + YP09.r_hi r <= d \/ d + len <= base_val E (YP09.r_base r) + YP09.r_lo r
\/ YP09.r_hi r <= YP09.r_lo r) ->
(forall r a, In r (ss_mem ss) -> base_val E (YP09.r_base r) + YP09.r_lo r <= a < base_val E (YP09.r_base r) + YP09.r_hi r -> 0 <= a < 2 ^ 64) ->
(forall r a, In r (ss_mem ss) -> base_val E (YP09.r_base r) + YP09.r_wlo r <= a < base_val E (YP09.r_base r) + YP09.r_whi r ->
(0 <= a < TFIB_IMG_LO) \/ (TFIB_IMG_END <= a < 2 ^ 64)) ->
(forall regs' mem' mat',
st_ok tfibsegs (havoc E k (map (getr regs') [11; 12; 13; 14; 15; 16]%bv))
(ss_after_stretch ss (ss_mem ss) k [11; 12; 13; 14; 15; 16]%bv retpc)
(restrict (w_H W) (mkst regs' (Z_to_bv 64 retpc) mem' (seg_rom tfibsegs))) ->
getr regs' 10 = Z_to_bv 64 d ->
(forall x : word, ~ (d <= bv_unsigned x < d + len) -> mem' x = ms_mem ms x) ->
(forall a, apresent (w_H W) (ms_mem ms) a -> apresent (w_H W) mem' a) ->
(forall x : word, d <= bv_unsigned x < d + len -> mem' x = Some (Z_to_bv 8 (bv_unsigned (getr (ms_regs ms) 11) mod 256))) ->
SRr tfibsegs W (mkCfg (mkst regs' (Z_to_bv 64 retpc) mem' (seg_rom tfibsegs)) (with_vm_backing (m_vm_lazy md) mat' md)) Q) ->
SRr tfibsegs W (mkCfg ms md) Q.
Proof.
open_FH. intros k E ss ms md d len retpc Q HS Hrv Hpc Hat Hnc H10 H12 H1 Hlen Hd Hdl Hrpc Hrpc' Hpres Hext Hext64 Hwin HK.
pose proof Hwx_tfa as Hwx.
pose proof (st_ok_restrict_mkst tfibsegs (w_H W) E _ _ HS Hrv) as Hshape. rewrite Hpc in Hshape. rewrite Hshape.
set (mr := mrestrict (w_H W) (ms_mem ms)).
assert (SOK : store_ok tfibsegs mr (Z_to_bv 64 d) (Z.to_nat len) = true).
{ apply store_ok_of_all; rewrite unsigned_lit_small by (unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END in *; lia); [lia|]. intros x Hx.
pose proof (apresent_writable (w_H W) (ms_mem ms) (bv_unsigned x) ltac:(pose proof (u64_range x); unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END in *; lia) (Hpres (bv_unsigned x) ltac:(lia))) as Hw.
unfold writable_at in Hw. rewrite Z_to_bv_bv_unsigned in Hw. exact Hw. }
destruct (tfib_memset (Z_to_bv 64 d) (getr (ms_regs ms) 11) (Z_to_bv 64 len) (Z.to_nat len) mr (seg_rom tfibsegs) (ms_regs ms)
H10 eq_refl H12 ltac:(rewrite unsigned_lit_small by (unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END in *; lia); lia) SOK
ltac:(rewrite unsigned_lit_small by (unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END in *; lia); lia))
as (regs' & Hms & H10' & Hfr).
set (bs := repeat (Z_to_bv 8 (bv_unsigned (getr (ms_regs ms) 11) mod 256)) (Z.to_nat len)) in Hms.
assert (Hlenbs : Z.of_nat (length bs) = len) by (subst bs; rewrite repeat_length; lia).
eapply (SRr_msteps tfibsegs Hwx W _ _ md Q). { rewrite restrict_mkst_fx. exact Hms. }
intros model' Hsame Hcln. rewrite (same_but_materialized_wvb md model' Hsame).
rewrite H1. replace (v_jalr (Z_to_bv 64 retpc) 0) with (Z_to_bv 64 retpc).
2:{ unfold v_jalr, jalr_tgtZ. rewrite unsigned_lit_small by lia. f_equal. rewrite Z.add_0_r.
change (-2) with (- 2 ^ 1). rewrite land_neg_pow2 by lia. change (2 ^ 1) with 2.
replace (retpc mod 2) with 0; [lia|]. symmetry. apply Znumtheory.Zdivide_mod. apply (Z.divide_trans _ 4); [exists 2; reflexivity|].
apply Znumtheory.Zmod_divide; [lia | exact Hrpc]. }
change (unrestrict (w_H W) (ms_mem ms) (mkst regs' (Z_to_bv 64 retpc) (wbytes mr (Z_to_bv 64 d) bs) (seg_rom tfibsegs)))
with (mkst regs' (Z_to_bv 64 retpc) (munrestrict (w_H W) (ms_mem ms) (wbytes mr (Z_to_bv 64 d) bs)) (seg_rom tfibsegs)).
set (m1 := wbytes mr (Z_to_bv 64 d) bs) in *. set (m1full := munrestrict (w_H W) (ms_mem ms) m1).
assert (Hm1 : mrestrict (w_H W) m1full = m1).
{ pose proof (f_equal ms_mem (restrict_unrestrict_clean (w_H W) (ms_mem ms) _ Hcln)) as Em. cbn [ms_mem restrict unrestrict mkst] in Em. exact Em. }
assert (FR1 : forall x : word, ~ (d <= bv_unsigned x < d + len) -> m1 x = mr x).
{ intros x Hx. subst m1. destruct (Z_lt_le_dec (bv_unsigned x) d).
- apply wbytes_below; rewrite unsigned_lit_small by (unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END in *; lia); lia.
- apply wbytes_above; rewrite unsigned_lit_small by (unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END in *; lia); lia. }
assert (GR1 : mem_grows mr m1) by (subst m1; apply wbytes_grows).
apply (HK regs' m1full (m_vm_materialized model')).
- rewrite restrict_mkst_fx, Hm1.
unfold ss_atoms_lt in Hat. apply andb_prop in Hat as [Hat' Hrv']. apply andb_prop in Hat' as [Hat' HG]. apply andb_prop in Hat' as [Hr' Hm'].
apply (st_ok_after_stretch tfibsegs k E ss (restrict (w_H W) ms) regs' m1 (ss_mem ss) retpc [11; 12; 13; 14; 15; 16]%bv HS Hrv);
[ unfold ss_atoms_lt; rewrite Hr', Hm', HG, Hrv'; reflexivity
| exact (proj1 (st_ok_mem_ok tfibsegs E ss _ HS)) | exact Hnc | exact Hm' | apply submem_refl | reflexivity | reflexivity | | ].
+ intros r Hr. cbn [ms_regs restrict]. apply reg_in_false in Hr. cbn [In] in Hr.
destruct (base.decide (r = 10%bv)) as [->|N10]; [rewrite H10', H10; reflexivity|].
apply Hfr; intros ->; apply Hr; tauto.
+ apply Forall_forall. intros r Hr. cbn [ms_mem restrict]. fold mr. split.
* intros a Ha. unfold mbyte. rewrite (FR1 (Z_to_bv 64 a)); [reflexivity|].
rewrite unsigned_lit_small by (exact (Hext64 r a Hr Ha)). destruct (Hext r Hr) as [X|[X|X]]; lia.
* intros a Ha Hw. apply (writable_at_grows tfibsegs mr m1 a GR1 Hw).
- exact H10'.
- intros x Hx. subst m1full. unfold munrestrict. destruct (w_H W x) eqn:Hh; [reflexivity|].
rewrite (FR1 x Hx). subst mr. unfold mrestrict. rewrite Hh. reflexivity.
- intros a [Hh [b Hb]]. split; [exact Hh|]. subst m1full. unfold munrestrict. rewrite Hh.
assert (NN : m1 (Z_to_bv 64 a) <> None) by (apply GR1; subst mr; unfold mrestrict; rewrite Hh, Hb; discriminate).
destruct (m1 (Z_to_bv 64 a)) as [b'|]; [exists b'; reflexivity | exfalso; apply NN; reflexivity].
- intros x Hx. destruct (Hpres (bv_unsigned x) Hx) as [Hh _]. rewrite Z_to_bv_bv_unsigned in Hh.
subst m1full. unfold munrestrict. rewrite Hh. subst m1 bs. rewrite wbytes_repeat_spec by (rewrite unsigned_lit_small by (unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END in *; lia); lia).
rewrite unsigned_lit_small by (unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END in *; lia).
replace ((d <=? bv_unsigned x) && (bv_unsigned x <? d + Z.of_nat (Z.to_nat len))) with true; [reflexivity|].
symmetry. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.
Lemma notWIN_img : forall a, TFIB_IMG_LO <= a < TFIB_IMG_END -> ~ WIN a.
Proof. open_FH. intros a Ha Hw. destruct (WIN_zone a Hw) as (A & _). exact (A Ha). Qed.
Lemma notWIN_shb : forall a, kLowShadowBeg <= a < kHighMemBeg -> ~ WIN a.
Proof. open_FH. intros a Ha Hw. destruct (WIN_zone a Hw) as (_ & B & _). exact (B Ha). Qed.
Lemma notWIN_Thead : forall a, T <= a < T + 80 -> ~ WIN a.
Proof.
open_FH. intros a Ha Hw. pose proof derived_ranges as DR. pose proof LYB as LB.
pose proof stack_ivs as (IT & _). pose proof p_ivs as (PT & _). pose proof LYD as ((DPT & _) & _).
unfold zdisjoint in DPT. cbn [fst snd] in DPT.
unfold WIN, WINT, WINB in Hw. unfold kThreadObjSize, kPrimResvSize, kSpaceSize, kBatchBytes, DFSTACK, t_qc, t_unwinding, t_stats in *. unfold T in *. lia.
Qed.
Lemma notWIN_C : forall a, ly_C ly <= a < ly_C ly + 256 -> ~ WIN a.
Proof.
open_FH. intros a Ha Hw. pose proof derived_ranges as DR. pose proof LYB as LB.
pose proof stack_ivs as (_ & _ & IC & _). pose proof p_ivs as (_ & PC & _). pose proof LYD as ((_ & _ & _ & DPC & _) & (_ & _ & DTC & _) & _).
unfold zdisjoint in DPC, DTC. cbn [fst snd] in DPC, DTC.
unfold WIN, WINT, WINB in Hw. unfold kThreadObjSize, kPrimResvSize, kSpaceSize, kBatchBytes, DFSTACK, t_qc, t_unwinding, t_stats in *. unfold T in *. lia.
Qed.
Lemma notWIN_D : forall a, ly_D ly <= a < ly_D ly + 4096 -> ~ WIN a.
Proof.
open_FH. intros a Ha Hw. pose proof derived_ranges as DR. pose proof LYB as LB. pose proof LYBD as (D1 & D2 & PD & TD & DSTK).
pose proof N8_ge as [N8a N8b].
unfold WIN, WINT, WINB in Hw. destruct Hw as [Hw|[Hw|[Hw|[Hw|Hw]]]].
- clear - Ha Hw DSTK Hsp. unfold DFSTACK in *. lia.
- clear - Ha Hw TD. unfold t_qc, t_unwinding, t_stats, kThreadObjSize in *. unfold T in *. lia.
- destruct (Hp_static a ltac:(clear - Hw N8a; lia)) as (_ & _ & _ & _ & _ & ND). exact (ND Ha).
- destruct (Hp_static a ltac:(clear - Hw N8a; lia)) as (_ & _ & _ & _ & _ & ND). exact (ND Ha).
- clear - Ha Hw PD DR LB. unfold kPrimResvSize, kSpaceSize, kBatchBytes in *. lia.
Qed.
Lemma notWIN_NB : forall a, ly_NB ly <= a < ly_NB ly + kNodesBlockSize -> ~ WIN a.
Proof.
open_FH. intros a Ha Hw. pose proof derived_ranges as DR. pose proof LYB as LB.
pose proof stack_ivs as (_ & _ & _ & INB & _). pose proof p_ivs as (_ & _ & PNB & _). pose proof LYD as ((_ & DPNB & _) & (DTNB & _) & _).
unfold zdisjoint in DPNB, DTNB. cbn [fst snd] in DPNB, DTNB.
unfold WIN, WINT, WINB in Hw. unfold kThreadObjSize, kPrimResvSize, kSpaceSize, kBatchBytes, kNodesBlockSize, DFSTACK, t_qc, t_unwinding, t_stats in *. unfold T in *. lia.
Qed.
Lemma notWIN_SB : forall a, ly_SB ly <= a < ly_SB ly + kStoreBlockSize -> ~ WIN a.
Proof.
open_FH. intros a Ha Hw. pose proof derived_ranges as DR. pose proof LYB as LB.
pose proof stack_ivs as (_ & _ & _ & _ & ISB & _). pose proof p_ivs as (_ & _ & _ & PSB). pose proof LYD as ((_ & _ & DPSB & _) & (_ & DTSB & _) & _).
unfold zdisjoint in DPSB, DTSB. cbn [fst snd] in DPSB, DTSB.
unfold WIN, WINT, WINB in Hw. unfold kThreadObjSize, kPrimResvSize, kSpaceSize, kBatchBytes, kStoreBlockSize, DFSTACK, t_qc, t_unwinding, t_stats in *. unfold T in *. lia.
Qed.
End WF.
End c.
