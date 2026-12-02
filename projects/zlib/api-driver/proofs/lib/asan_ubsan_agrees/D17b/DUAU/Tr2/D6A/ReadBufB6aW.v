(*                      (helper for             ,                    ;     speed edition of the draft
                                   , proof only, statements unchanged; no ASan twin): the zify line #[local]; each
   run in the     OPEN-ASSERT split (symexF_open and ob_sc .. ob_acc word for word from            's ASan SetDict6aC
           , i.e. the placed DStA6a_B; runB_open = runB with symexF_open, rb_post = runB's own post step, run on each
   goal); the closers a_fin / z_fin written out at their call sites, one sentence per step (their tactics word for
   word, their fresh names plain). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                   (seat of the Both/ layer,           's piece                           ): THE WALK OF read_buf on the dsl BOTH image, made by                          from             's draft          (its header follows; its kit and its lemmas rbw_zero, rbw_a and rbw_mc, written over r4 of the contract) and my parts. Mine: (1) r5 of the contract (            's         ): avail_in < 2 ^ 32, so the draft's two entry lemmas are the cases avail < 2 ^ 31 (rbw_zero_lo, rbw_a_lo) and the cases of 2 ^ 31 and more are walked again with the sign-extended value (rbw_zero_hi, rbw_a_hi); RB_FALL names the stream's written bytes exactly ((strm, 12); (strm + 16, 8)); (2) the walk behind the copy: the facts every memory of the path keeps (rb_facts), the runs to the checksum (rbw_b1 / rbw_b2 / rbw_b0), the two checksum calls (rbw_ad, rbw_cr), the store of the answer (rbw_c1, rbw_d2), the tail (rbw_tail); (3) the assembly: rbw_pos, rbw_all, and the theorem read_buf_run6aF_ok. *)
(*                         (          's piece                             ): the WALK of read_buf on the dsl BOTH
   image, proving Both/D6A/ReadBufB6a.read_buf_run6aF from the three callees' footprint contracts
   (CalleeFk6a.asan_memcpy_run6aFk, CkStmtF6a.adler32_run6aF / crc32_run6aF). E1/SymEx2F's symexF runs, cut at the
   calls (b4_skel / b4_path5 over both-patched.dis                                                , EV-*.tsv):
   - z1 / z2: len = 0 (avail < size, or not), entry to the return;
   - a1 / a2: len > 0, entry to __asan_memcpy;
   - b1 / b2 / b0: back from __asan_memcpy (+0xa8) to adler32 (wrap = 1), crc32 (wrap = 2), or the return;
   - c1 / d2: back from adler32 (+0x118) / crc32 (+0x14c) to the return. *)
(* RETARGET (            ,     hand retarget,                     ): the 11-15 DECIMAL image values in code, which retarget_r5 does not rewrite, named by hand: R1 x1, R3 x4, R4 x14. R1 = the image range as AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo); R2 = the image's shadow as shadow_of img_lo .. shadow_of img_hi (the placed AU FillWinF6aK.fwf_facts form); R3 = ShadowA.A_SHGOT's AddrAU name; R4 = ShadowA.A_SHVAR's AddrAU name. No 11-15 address literal is left in comments: listing addresses are written function + offset (                      ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CkStmtF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlign6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ReadBufK6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ReadBufB6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*            #[local] (             a new text sets the flag locally) *)
Unset Lia Cache. Unset Nia Cache.
(*               (helper, proof only): the text-local LiaFastL lia (as            's ASan SetDict6aB         ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the runs stop at the three callees and their returns *)
Definition rbCA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat]
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_adler32;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32;
     (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf + 0xa8));
     (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf + 0x118));
     (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf + 0x14c));
     (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf + 0x158))] [].

(* the values the runs name: 32 strm, 33 usp, 34 size, 35 buf, 36 ra, 37 avail, 38 next_in, 39 len, 40 state,
   41 wrap, 42 adler, 43 total, 44 .. 51 the caller's s0 s1 s2 .. s7, 52 the checksum's answer *)
Definition rbVB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 48); (34%nat, 2 ^ 31); (35%nat, 2 ^ 64);
                             (36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64); (39%nat, 2 ^ 31);
                             (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
                             (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64);
                             (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64);
                             (52%nat, 2 ^ 64)].
(*       , r5: the same table with avail (value 37) below 2 ^ 32, for the runs with avail_in of 2 ^ 31 and more *)
Definition rbVBh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 48); (34%nat, 2 ^ 31); (35%nat, 2 ^ 64);
                              (36%nat, 2 ^ 64); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 31);
                              (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
                              (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64);
                              (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64);
                              (52%nat, 2 ^ 64)].

Lemma mem_inv_wb : forall (m : word -> option byte) (a : Z) (bs : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m a (Z.of_nat (length bs)) -> 0 <= a ->
  a + Z.of_nat (length bs) <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros m a bs H HM Ha Hb x b Hx.
  destruct (Z_le_dec a (bv_unsigned x)) as [L1|L1];
    [destruct (Z_lt_dec (bv_unsigned x) (a + Z.of_nat (length bs))) as [L2|L2]|].
  - specialize (HM x ltac:(lia)). destruct (m x) as [b'|] eqn:E; [|contradiction]. exact (H x b' E).
  - rewrite wbytes_inside in Hx by lia. exact (H x b Hx).
  - rewrite wbytes_inside in Hx by lia. exact (H x b Hx).
Qed.

Lemma wb_grows_pt : forall bs (m : word -> option byte) (a x : word), m x <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m a bs x <> None.
Proof using . intros bs m a x H. exact (wbytes_grows bs m a x H). Qed.

(* the registers: from the run's frame fact, or the value symex gives (TrSmallF6a's regback / reg_frame) *)
Ltac rb_regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in x _ = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr RA x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr RA r = _ |- _ => rewrite H end ]
      end ]).
Ltac rb_reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.reg_enum r) as E; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [rb_regback] | solve [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr; cbn; reflexivity]] |]); destruct E.

(* the registers read_buf's runs and callees may change; the rest (zero, gp, tp, s8 - s11) pass through *)
Definition RB_TCH : list reg :=
  [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 28; 29; 30; 31]%bv.

(* a proposition lia does not look into: the separation premises a step does not use stay out of its case splits *)
Definition rb_hide (P : Prop) : Prop := P.
Lemma rb_hide_intro : forall P : Prop, P -> rb_hide P.
Proof using . intros P H. exact H. Qed.

Lemma cell_write_same_eq : forall (m : word -> option byte) (a : Z) (w : nat) (v v' : Z), v = v' -> 0 <= a ->
  a + Z.of_nat w <= 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes w v)) a w v'.
Proof using . intros m a w v v' <- Ha Hw. apply cell_write_same; assumption. Qed.

(* J6BA/IbRt6a.shw_grow / asan_win_grow, over the both layer's names *)
Lemma shw_growB : forall (m m' : word -> option byte) (a n : Z),
  (forall x : word, m x <> None -> m' x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' a n.
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros m m' a n HG (W0 & W1 & W).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at.
  split; [exact W0|]. split; [exact W1|].
  intros i Hi. specialize (W i Hi). unfold wview in *.
  destruct (m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of a + i))) eqn:E1; [discriminate|].
  destruct (m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of a + i))) eqn:E2;
    [exfalso; apply (HG _ ltac:(rewrite E2; discriminate)); exact E1|].
  exact W.
Qed.

Lemma asan_win_growB : forall (m m' : word -> option byte) (P n : Z),
  (forall x : word, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m' P n.
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros m m' P n HG (A & B & RLO & RHI & H1 & H2 & H3 & H4 & H5).
  split; [exact A|]. split; [exact B|]. exists RLO, RHI.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. exact (shw_growB m m' _ _ HG H5).
Qed.

(* a cell of a memory built by stores: the store that wrote it, under the later ones that missed it *)
Ltac cell_wb :=
  first [ apply cell_write_same_eq; [rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small, ?Z.mod_small by lia; lia | lia | lia]
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
          [cell_wb | lia | lia | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia] ].

(*        (r5 of the contract: avail_in < 2 ^ 32): the sign-extended avail_in of 2 ^ 31 and more *)
Lemma szwrap32_hi : forall a, 2 ^ 31 <= a < 2 ^ 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 a = a - 2 ^ 32.
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros a H. unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31).
  replace (a + 2 ^ 31) with ((a - 2 ^ 31) + 1 * 2 ^ 32) by (change (2 ^ 32) with (2 ^ 31 + 2 ^ 31); lia).
  rewrite Z.mod_add by lia.
  rewrite (Z.mod_small (a - 2 ^ 31)) by (change (2 ^ 32) with (2 ^ 31 + 2 ^ 31) in *; lia).
  change (2 ^ 32) with (2 ^ 31 + 2 ^ 31). lia.
Qed.

(*         cell_wb, with the cells of the memory under the stores taken from the context *)
Ltac cell_wbA :=
  first [ eassumption
        | apply cell_write_same_eq; [rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small, ?Z.mod_small by lia; lia | lia | lia]
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
          [cell_wbA | lia | lia | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia] ].

Section RBW.
Variables (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m0 : word -> option byte) (regs : bvmap 5 word)
  (strm buf size next_in avail total adler state wrap : Z) (bs : list byte) (usp : Z) (ra : word).
Local Abbreviation L := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a avail size).

Hypothesis HS1 : 1 <= strm.
Hypothesis HS8 : strm mod 8 = 0.
Hypothesis HS63 : strm + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A <= 2 ^ 63.
Hypothesis CNI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 strm 8 next_in.
Hypothesis CAV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 (strm + 8) 4 avail.
Hypothesis CTO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 (strm + 16) 8 total.
Hypothesis CST : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 (strm + 56) 8 state.
Hypothesis CAD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 (strm + 96) 8 adler.
Hypothesis HT1 : 1 <= state.
Hypothesis HT8 : state mod 8 = 0.
Hypothesis HT63 : state + 56 <= 2 ^ 63.
Hypothesis CWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 (state + 48) 4 wrap.
Hypothesis HSTZ : state + 52 <= strm \/ strm + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A <= state + 48.
Hypothesis BNI : 0 <= next_in < 2 ^ 64.
Hypothesis BAV : 0 <= avail < 2 ^ 32.
Hypothesis BSZ : 0 <= size < 2 ^ 31.
Hypothesis BTO : 0 <= total < 2 ^ 64.
Hypothesis BAD : 0 <= adler < 2 ^ 64.
Hypothesis BWR : 0 <= wrap < 2 ^ 31.
Hypothesis HCAN : wrap = 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.adler_canon adler.
Hypothesis HLB : Z.of_nat (length bs) = L.
Hypothesis HPOS : 0 < L ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw next_in) (length bs) = Some bs
  /\ 1 <= next_in /\ next_in + L < 2 ^ 64
  /\ 1 <= buf /\ buf + L < 2 ^ 64
  /\ (buf + L <= next_in \/ next_in + L <= buf)
  /\ (buf + L <= strm \/ strm + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A <= buf)
  /\ (next_in + L <= strm \/ strm + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A <= next_in)
  /\ (buf + L <= state + 48 \/ state + 52 <= buf)
  /\ (buf + L <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT + 8 <= buf)
  /\ (buf + L <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR + 8 <= buf)
  /\ (buf + L <= usp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A \/ usp <= buf)
  /\ (next_in + L <= usp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A \/ usp <= next_in)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m0 buf L
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 next_in L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 buf L
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m0 next_in L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m0 buf L
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng buf L.
Hypothesis HZW : strm + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A <= usp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A \/ usp <= strm.
Hypothesis HWW : state + 52 <= usp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A \/ usp <= state + 48.
Hypothesis SZ0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 strm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A.
Hypothesis SW0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 (state + 48) 4.
Hypothesis AZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng strm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A.
Hypothesis AW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (state + 48) 4.
Hypothesis MZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m0 strm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A.
Hypothesis IZ1 : strm + 24 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= strm.
Hypothesis IZ2 : strm + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= strm + 96.
Hypothesis RTC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m0.
Hypothesis SHB0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0.
Hypothesis CKT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m0.
Hypothesis MI0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0.
Hypothesis HHI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= usp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A.
Hypothesis H47 : usp <= 2 ^ 47.
Hypothesis SSTK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m0 usp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A.
Hypothesis MSTK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m0 (usp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A.
Hypothesis RET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis P1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra.
Hypothesis P2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw usp.
Hypothesis P10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm.
Hypothesis P11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf.
Hypothesis P12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw size.
Hypothesis RI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Hypothesis RK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (usp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A.
Hypothesis RZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG strm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A.
Hypothesis RZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of strm) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz strm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A)).
Hypothesis RW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (state + 48) 4.
Hypothesis RWs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (state + 48)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (state + 48) 4)).
Hypothesis RPOS : 0 < L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG next_in L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG buf L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG next_in L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG buf L.
Hypothesis RCK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.ck_tabs_rngF RNG.
(* the three callees' footprint contracts *)
Hypothesis MEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memcpy_run6aFk.
Hypothesis ADLER : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.adler32_run6aF.
Hypothesis CRC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.crc32_run6aF.

(* the shadow ranges in the executor's form *)
Lemma RZd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 104 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using BAD BAV BNI BSZ BTO BWR HS1 RZs bs state. apply TrAlign6a.shz_rng_divA; [lia | lia | exact RZs]. Qed.
Lemma RWd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ((state + 48) / 2 ^ 3 + 2147450880) ((state + 48 + 4 - 1) / 2 ^ 3 - (state + 48) / 2 ^ 3 + 1).
Proof using BAD BAV BNI BSZ BTO BWR HT1 RWs bs strm. apply TrAlign6a.shz_rng_divA; [lia | lia | exact RWs]. Qed.
Lemma RK' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (usp - 4176) 4176.
Proof using RK. exact RK. Qed.

(** len > 0: what the path changes (the post's agree_out list, its stack part narrowed to the window) *)
(*       , r5: the stream's written bytes named exactly: next_in and avail_in (strm, 12), total_in (strm + 16, 8) *)
Definition RB_FALL : list (Z * Z) :=
  [(buf, L); (strm, 12); (strm + 16, 8); (strm + 96, 8); (usp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A)].

(* the frame read_buf saves at entry, at the addresses symex writes: ra and s0 - s7 *)
Definition rb_fr (M : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (usp + -8) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (usp + -16) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (usp + -24) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (usp + -32) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (usp + -40) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (usp + -48) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (usp + -56) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (usp + -64) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (usp + -72) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23)).

(* the memory between the steps of the len > 0 path: the changes inside RB_FALL, the frame, the four stream cells
   the path writes *)
Definition rb_inv (M : word -> option byte) (nin av tot ad : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out RB_FALL m0 M /\ (forall x, m0 x <> None -> M x <> None)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M
  /\ rb_fr M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M strm 8 nin /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (strm + 8) 4 av
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (strm + 16) 8 tot /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (strm + 96) 8 ad.

Lemma rb_fall_nogap : 0 < L -> forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges RB_FALL x -> x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= x.
Proof using AZ HHI HPOS.   (*            pinned (           ), the Section names this proof uses *)
  intros LP x Hx.
  destruct (HPOS LP) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AMB).
  pose proof AZ as AZ'. pose proof HHI as HHI'.
  clear -Hx AMB AZ' HHI' H47.
  unfold RB_FALL, RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A, amem_rng, HIGHMEM_LO, SHB in *. cbn [in_franges] in Hx. lia.
Qed.

Lemma rb_fr_agree : forall (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (M M' : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F M M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges F (usp - 72) 72 -> rb_fr M -> rb_fr M'.
Proof using H47 HHI.   (*            pinned (           ), the Section names this proof uses *)
  intros F M M' HA HD (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  pose proof HHI as HHI'. unfold RB_STK6A, RB_FR6A, AM_STK, HIGHMEM_LO in HHI'.
  clear -HA HD F1 F2 F3 F4 F5 F6 F7 F8 F9 HHI' H47.
  unfold rb_fr.
  repeat match goal with |- _ /\ _ => split end;
    (eapply cell_agree_out; [exact HA | intros y Hy; apply HD; lia | lia | lia | eassumption]).
Qed.

(* every disjunction in the context, hidden from lia *)
Local Ltac hide_all := repeat match goal with H : _ \/ _ |- _ => apply rb_hide_intro in H end.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [state] => eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ RWd); [reflexivity | lia | div_lia0]
      | _ => eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ RZd); [reflexivity | lia | div_lia0]
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [usp] => acc_by RK'
      | context [state] => acc_by RW
      | context [strm] => acc_by RZ
      | _ => acc_by RI
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc ].

Local Ltac runB vb fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs rbCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds pins pv rv := runB rbVB fuel dirs rds pins pv rv.
(*             (    speed, ENGINE rows: the OPEN-ASSERT split of                      ): symexF_open and ob_sc .. ob_acc
   word for word from the placed                             (             's r2 port of E1.SymEx2F's symexF);
   runC_open = runC with symexF_open; runC_tail = runC's own tail *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
(*             (    speed,       sdcp1b): ob_acc / ob_sc cut after their symex_cbn (which makes the goals) *)
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_closeC := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.
(*               (helper): runB with symexF left open (its six obligations closed at the call sites) and its post
   step run afterwards on each goal (rb_post): the same tactics in the same order *)
Local Ltac runB_open vb fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF_open s6a_segs rbCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_open fuel dirs rds pins pv rv := runB_open rbVB fuel dirs rds pins pv rv.
Local Ltac rb_post :=
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* the end of a run whose only stores are read_buf's frame (the saved registers): the registers back, the memory facts *)
Local Ltac z_fin HR Hms MK :=
  let E1 := fresh "E1" in let E2 := fresh "E2" in let E10 := fresh "E10" in let E8 := fresh "E8" in
  let E9 := fresh "E9" in let E18 := fresh "E18" in let E19 := fresh "E19" in let E20 := fresh "E20" in
  let E21 := fresh "E21" in let E22 := fresh "E22" in let E23 := fresh "E23" in
  symex_reg HR (1%bv : reg) as E1; symex_reg HR (2%bv : reg) as E2; symex_reg HR (10%bv : reg) as E10;
  symex_reg HR (8%bv : reg) as E8; symex_reg HR (9%bv : reg) as E9; symex_reg HR (18%bv : reg) as E18;
  symex_reg HR (19%bv : reg) as E19; symex_reg HR (20%bv : reg) as E20; symex_reg HR (21%bv : reg) as E21;
  symex_reg HR (22%bv : reg) as E22; symex_reg HR (23%bv : reg) as E23;
  lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
    let AG1 := fresh "AG1" in let GR1 := fresh "GR1" in let MI1 := fresh "MI1" in
    assert (AG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(usp - 4176, 4176)] m0 M)
      by (repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
                  [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                   | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl);
    assert (GR1 : forall x, m0 x <> None -> M x <> None)
      by (intros x Hx; repeat apply wb_grows_pt; exact Hx);
    assert (MI1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M)
      by (repeat (apply mem_inv_wb;
                  [| intros x Hx; repeat apply wb_grows_pt; apply MK; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx; lia
                   | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
          exact MI0);
    exists R, M;
    split; [rewrite <- P1; exact Hms|];
    split; [rewrite E10; f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a; destruct (Z.ltb_spec avail size); lia|];
    split; [rewrite E2; f_equal; lia|];
    split; [rb_reg_frame|];
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_weaken; [exact AG1 | intros x Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in *; lia]|];
    split; [exact GR1|];
    split; [exact MI1|];
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_agree; [exact AG1 | | exact SSTK];
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.nogap_apart_shadow; [ | lia | lia | lia];
    intros x [Hx|[]]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; lia
  end.

(** len = 0: the frame, the length test, the return *)
Lemma rbw_zero_lo : avail < 2 ^ 31 -> L = 0 ->
  exists (regs' : bvmap 5 word) (m1 : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF) m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs' ra m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw usp
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_CLOB6A = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out usp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A) m0 m1
    /\ (forall x, m0 x <> None -> m1 x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 usp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A.
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CAV H47 HHI HS1 HS63 HS8 HT1 HZW MI0 MSTK MZ P1 P10 P12 P2 RET RI RK RZ RZs SHB0 SSTK SZ0 bs.   (*            pinned (           ), the Section names this proof uses *)
  intros AV31 L0. unfold rb_len6a in L0.
  (* the zero path touches only the frame and the avail cell: the other disjunctions stay out of lia's way *)
  clear HPOS RPOS HSTZ HWW IZ1 IZ2.
  destruct (shbase_cells s6a_segs m0 SHB0) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs m0 (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs m0 (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof CAV as RAV. unfold cell in RAV.
  pose proof MSTK as MK. pose proof MZ as MZ'. unfold mapped in MK, MZ'.
  pose proof AZ as AZ'. pose proof AW as AW'. unfold amem_rng in AZ', AW'.
  unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A, HIGHMEM_LO, SHB in *.
  replace (zw A6A_READ_BUF) with ((waddr! AddrAU.f_read_buf) : word) by (apply bv_eq; reflexivity).
  destruct (Z.ltb_spec avail size) as [T|T].
  - run_open 60%nat [false; false; false; true; true]
        [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 37)]
        [(10, EVar 32); (2, EVar 33); (12, EVar 34)] [strm; usp; size; 0; 0; avail]
        NoVals.
    (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (3) *)
    6: acc_open.
    22-27: (try symexF_acc).
    16-21: (try symexF_acc).
    10-15: (try symexF_acc).
    6-9: (try symexF_acc).
    (* ob_acc: 22 goals, bulk 3.40 s, about 0.15 s each *)
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
        unfold rg_goal; cbn [fst snd]; symex_cbn;
        repeat match goal with |- context [Z.to_nat ?e] =>
          let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end).
    16-17: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    14-15: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    12-13: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    10-11: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    8-9: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    6-7: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    5: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    (* ob_rg: 13 goals, bulk 4.50 s, about 0.35 s each *)
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc.
    3: rb_post. 2: rb_post. 1: rb_post.
    (*               (helper): z_fin written out, one sentence per step *)
    symex_reg HR (1%bv : reg) as E1.
    symex_reg HR (2%bv : reg) as E2.
    symex_reg HR (10%bv : reg) as E10.
    symex_reg HR (8%bv : reg) as E8.
    symex_reg HR (9%bv : reg) as E9.
    symex_reg HR (18%bv : reg) as E18.
    symex_reg HR (19%bv : reg) as E19.
    symex_reg HR (20%bv : reg) as E20.
    symex_reg HR (21%bv : reg) as E21.
    symex_reg HR (22%bv : reg) as E22.
    symex_reg HR (23%bv : reg) as E23.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        assert (AG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(usp - 4176, 4176)] m0 M)
              by (repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
                          [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                           | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
                  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl)
      end.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        assert (GR1 : forall x, m0 x <> None -> M x <> None)
              by (intros x Hx; repeat apply wb_grows_pt; exact Hx)
      end.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        assert (MI1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M)
              by (repeat (apply mem_inv_wb;
                          [| intros x Hx; repeat apply wb_grows_pt; apply MK; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx; lia
                           | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
                  exact MI0)
      end.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        exists R, M
      end.
    split; [rewrite <- P1; exact Hms|].
    split; [rewrite E10; f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a; destruct (Z.ltb_spec avail size); lia|].
    split; [rewrite E2; f_equal; lia|].
    split; [rb_reg_frame|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_weaken; [exact AG1 | intros x Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in *; lia]|].
    split; [exact GR1|].
    split; [exact MI1|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_agree; [exact AG1 | | exact SSTK].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; lia.
  - run_open 60%nat [false; false; false; false; true]
        [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 37)]
        [(10, EVar 32); (2, EVar 33); (12, EVar 34)] [strm; usp; size; 0; 0; avail]
        NoVals.
    (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (3) *)
    6: acc_open.
    21-27: (try symexF_acc).
    14-20: (try symexF_acc).
    7-13: (try symexF_acc).
    6: (try symexF_acc).
    (* ob_acc: 22 goals, bulk 2.95 s, about 0.13 s each *)
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
        unfold rg_goal; cbn [fst snd]; symex_cbn;
        repeat match goal with |- context [Z.to_nat ?e] =>
          let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end).
    15-17: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    12-14: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    9-11: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    6-8: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    5: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    (* ob_rg: 13 goals, bulk 4.27 s, about 0.33 s each *)
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc.
    3: rb_post. 2: rb_post. 1: rb_post.
    (*               (helper): z_fin written out, one sentence per step *)
    symex_reg HR (1%bv : reg) as E1.
    symex_reg HR (2%bv : reg) as E2.
    symex_reg HR (10%bv : reg) as E10.
    symex_reg HR (8%bv : reg) as E8.
    symex_reg HR (9%bv : reg) as E9.
    symex_reg HR (18%bv : reg) as E18.
    symex_reg HR (19%bv : reg) as E19.
    symex_reg HR (20%bv : reg) as E20.
    symex_reg HR (21%bv : reg) as E21.
    symex_reg HR (22%bv : reg) as E22.
    symex_reg HR (23%bv : reg) as E23.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        assert (AG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(usp - 4176, 4176)] m0 M)
              by (repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
                          [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                           | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
                  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl)
      end.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        assert (GR1 : forall x, m0 x <> None -> M x <> None)
              by (intros x Hx; repeat apply wb_grows_pt; exact Hx)
      end.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        assert (MI1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M)
              by (repeat (apply mem_inv_wb;
                          [| intros x Hx; repeat apply wb_grows_pt; apply MK; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx; lia
                           | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
                  exact MI0)
      end.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        exists R, M
      end.
    split; [rewrite <- P1; exact Hms|].
    split; [rewrite E10; f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a; destruct (Z.ltb_spec avail size); lia|].
    split; [rewrite E2; f_equal; lia|].
    split; [rb_reg_frame|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_weaken; [exact AG1 | intros x Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in *; lia]|].
    split; [exact GR1|].
    split; [exact MI1|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_agree; [exact AG1 | | exact SSTK].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; lia.
Qed.

(** len > 0, step a (runs a1 / a2): the frame, the length, avail_in -= len, up to the __asan_memcpy call *)
Local Ltac a_fin HR Hms MK MZ' :=
  let E1 := fresh "E1" in let E2 := fresh "E2" in let E8 := fresh "E8" in let E9 := fresh "E9" in
  let E10 := fresh "E10" in let E11 := fresh "E11" in let E12 := fresh "E12" in let E18 := fresh "E18" in
  let E19 := fresh "E19" in let E21 := fresh "E21" in let E22 := fresh "E22" in
  symex_reg HR (1%bv : reg) as E1; symex_reg HR (2%bv : reg) as E2; symex_reg HR (8%bv : reg) as E8;
  symex_reg HR (9%bv : reg) as E9; symex_reg HR (10%bv : reg) as E10; symex_reg HR (11%bv : reg) as E11;
  symex_reg HR (12%bv : reg) as E12; symex_reg HR (18%bv : reg) as E18; symex_reg HR (19%bv : reg) as E19;
  symex_reg HR (21%bv : reg) as E21; symex_reg HR (22%bv : reg) as E22;
  lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
    let AGa := fresh "AGa" in
    assert (AGa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(usp + -80, 80); (strm + 8, 4)] m0 M)
      by (repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
                  [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                   | intros ? ?; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in *; lia]);
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl);
    exists R, M;
    split; [exact Hms|];
    split; [rewrite E1; apply bv_eq; vm_compute; reflexivity|];
    split; [rewrite E2; f_equal; lia|];
    split; [rewrite E10; f_equal; lia|];
    split; [rewrite E11; f_equal; lia|];
    split; [rewrite E12; f_equal; lia|];
    split; [rewrite E8; f_equal; lia|];
    split; [rewrite E9; f_equal; lia|];
    split; [rewrite E18; f_equal; lia|];
    split; [rewrite E19; f_equal; lia|];
    split; [rewrite E21; f_equal; lia|];
    split; [rewrite E22; f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia|];
    split; [rb_reg_frame|];
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rt_cellsA_agree; [exact RTC | exact AGa |];
            intros ? Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hx; unfold rb_hide in IZ1;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia|];
    unfold rb_inv, rb_fr, RB_FALL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_weaken; [exact AGa | intros ? Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in *; lia]|];
    split; [intros ? Hx; repeat apply wb_grows_pt; exact Hx|];
    split; [repeat (apply mem_inv_wb;
                    [| intros ? Hx; repeat apply wb_grows_pt; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx;
                       first [apply MK; lia | apply MZ'; lia]
                     | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
            exact MI0|];
    split; [repeat match goal with |- _ /\ _ => split end; cell_wb|];
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CNI]|];
    split; [first [cell_wb
                  | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.cell_mod OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ 4%nat);
                    [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; lia
                    | change (8 * Z.of_nat 4) with 32; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_mod; f_equal; lia]]|];
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CTO]|];
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CAD]
  end.

Lemma rbw_a_lo : avail < 2 ^ 31 -> 0 < L -> exists (R : bvmap 5 word) (M : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF) m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 168) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (usp + -80)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw next_in /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm / 2 ^ 3 + 2147450880)
  /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r RB_TCH = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M
  /\ rb_inv M next_in (avail - L) total adler.
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CAD CAV CNI CTO H47 HHI HPOS HS1 HS63 HS8 HT1 HZW IZ1 MI0 MSTK MZ P10 P11 P12 P2 RI RK RTC RZ RZs SHB0 SZ0 ra.   (*            pinned (           ), the Section names this proof uses *)
  intros AV31 LP.
  destruct (HPOS LP) as (_ & _ & _ & BU1 & BU2 & _).
  assert (LV : (avail < size /\ L = avail) \/ (size <= avail /\ L = size))
    by (unfold rb_len6a; destruct (Z.ltb_spec avail size); lia).
  (* the run touches only the frame and the stream cells: the other disjunctions stay out of lia's way *)
  clear HPOS RPOS HSTZ HWW IZ2 HCAN.
  apply rb_hide_intro in IZ1.
  destruct (shbase_cells s6a_segs m0 SHB0) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs m0 (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs m0 (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof CAV as RAV. unfold cell in RAV. pose proof CNI as RNI. unfold cell in RNI.
  pose proof MSTK as MK. pose proof MZ as MZ'. unfold mapped in MK, MZ'.
  pose proof AZ as AZ'. pose proof AW as AW'. unfold amem_rng in AZ', AW'.
  pose proof (u64_range ra) as URA.
  unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A, HIGHMEM_LO, SHB in *.
  replace (zw A6A_READ_BUF) with ((waddr! AddrAU.f_read_buf) : word) by (apply bv_eq; reflexivity).
  destruct LV as [[T LV]|[T LV]].
  - run_open 80%nat [false; false; false; true; false; false; false]
        [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 38)]
        [(10, EVar 32); (2, EVar 33); (12, EVar 34); (11, EVar 35)]
        [strm; usp; size; buf; bv_unsigned ra; avail; next_in] NoVals.
    (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (6) *)
    6: acc_open.
    18-22: (try symexF_acc).
    13-17: (try symexF_acc).
    8-12: (try symexF_acc).
    6-7: (try symexF_acc).
    (* ob_acc: 17 goals, bulk 3.10 s, about 0.18 s each *)
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
        unfold rg_goal; cbn [fst snd]; symex_cbn;
        repeat match goal with |- context [Z.to_nat ?e] =>
          let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end).
    17-19: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    14-16: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    11-13: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    8-10: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    5-7: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    (* ob_rg: 15 goals, bulk 4.56 s, about 0.30 s each *)
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: sc_open.
    11-18: symex_auto.
    3-10: symex_auto.
    1-2: symex_auto.
    (* ob_sc: 18 goals, bulk 2.15 s, about 0.12 s each *)
    6: rb_post. 5: rb_post. 4: rb_post. 3: rb_post. 2: rb_post. 1: rb_post.
    (*               (helper): a_fin written out, one sentence per step *)
    symex_reg HR (1%bv : reg) as E1.
    symex_reg HR (2%bv : reg) as E2.
    symex_reg HR (8%bv : reg) as E8.
    symex_reg HR (9%bv : reg) as E9.
    symex_reg HR (10%bv : reg) as E10.
    symex_reg HR (11%bv : reg) as E11.
    symex_reg HR (12%bv : reg) as E12.
    symex_reg HR (18%bv : reg) as E18.
    symex_reg HR (19%bv : reg) as E19.
    symex_reg HR (21%bv : reg) as E21.
    symex_reg HR (22%bv : reg) as E22.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        assert (AGa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(usp + -80, 80); (strm + 8, 4)] m0 M)
              by (repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
                          [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                           | intros ? ?; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in *; lia]);
                  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl)
      end.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        exists R, M
      end.
    split; [exact Hms|].
    split; [rewrite E1; apply bv_eq; vm_compute; reflexivity|].
    split; [rewrite E2; f_equal; lia|].
    split; [rewrite E10; f_equal; lia|].
    split; [rewrite E11; f_equal; lia|].
    split; [rewrite E12; f_equal; lia|].
    split; [rewrite E8; f_equal; lia|].
    split; [rewrite E9; f_equal; lia|].
    split; [rewrite E18; f_equal; lia|].
    split; [rewrite E19; f_equal; lia|].
    split; [rewrite E21; f_equal; lia|].
    split; [rewrite E22; f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia|].
    split; [rb_reg_frame|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rt_cellsA_agree; [exact RTC | exact AGa |];
      intros ? Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hx; unfold rb_hide in IZ1;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia|].
    unfold rb_inv, rb_fr, RB_FALL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_weaken; [exact AGa | intros ? Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in *; lia]|].
    split; [intros ? Hx; repeat apply wb_grows_pt; exact Hx|].
    split; [repeat (apply mem_inv_wb;
              [| intros ? Hx; repeat apply wb_grows_pt; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx;
                 first [apply MK; lia | apply MZ'; lia]
               | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
      exact MI0|].
    split.
    1: repeat match goal with |- _ /\ _ => split end.
    9: cell_wb.
    8: cell_wb.
    7: cell_wb.
    6: cell_wb.
    5: cell_wb.
    4: cell_wb.
    3: cell_wb.
    2: cell_wb.
    1: cell_wb.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CNI]|].
    split; [first [cell_wb
      | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.cell_mod OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ 4%nat);
        [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; lia
        | change (8 * Z.of_nat 4) with 32; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_mod; f_equal; lia]]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CTO]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CAD].
  - run_open 80%nat [false; false; false; false; false; false; false]
        [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 38)]
        [(10, EVar 32); (2, EVar 33); (12, EVar 34); (11, EVar 35)]
        [strm; usp; size; buf; bv_unsigned ra; avail; next_in] NoVals.
    (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (6) *)
    6: acc_open.
    18-22: (try symexF_acc).
    13-17: (try symexF_acc).
    8-12: (try symexF_acc).
    6-7: (try symexF_acc).
    (* ob_acc: 17 goals, bulk 3.31 s, about 0.19 s each *)
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
        unfold rg_goal; cbn [fst snd]; symex_cbn;
        repeat match goal with |- context [Z.to_nat ?e] =>
          let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end).
    18-19: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    16-17: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    14-15: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    12-13: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    10-11: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    8-9: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    6-7: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    5: (try (split; [lia|]); try (split; [lia|]); symex_auto).
    (* ob_rg: 15 goals, bulk 5.05 s, about 0.34 s each *)
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: sc_open.
    12-18: symex_auto.
    5-11: symex_auto.
    1-4: symex_auto.
    (* ob_sc: 18 goals, bulk 2.26 s, about 0.13 s each *)
    6: rb_post. 5: rb_post. 4: rb_post. 3: rb_post. 2: rb_post. 1: rb_post.
    (*               (helper): a_fin written out, one sentence per step *)
    symex_reg HR (1%bv : reg) as E1.
    symex_reg HR (2%bv : reg) as E2.
    symex_reg HR (8%bv : reg) as E8.
    symex_reg HR (9%bv : reg) as E9.
    symex_reg HR (10%bv : reg) as E10.
    symex_reg HR (11%bv : reg) as E11.
    symex_reg HR (12%bv : reg) as E12.
    symex_reg HR (18%bv : reg) as E18.
    symex_reg HR (19%bv : reg) as E19.
    symex_reg HR (21%bv : reg) as E21.
    symex_reg HR (22%bv : reg) as E22.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        assert (AGa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(usp + -80, 80); (strm + 8, 4)] m0 M)
              by (repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
                          [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                           | intros ? ?; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in *; lia]);
                  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl)
      end.
    lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
        exists R, M
      end.
    split; [exact Hms|].
    split; [rewrite E1; apply bv_eq; vm_compute; reflexivity|].
    split; [rewrite E2; f_equal; lia|].
    split; [rewrite E10; f_equal; lia|].
    split; [rewrite E11; f_equal; lia|].
    split; [rewrite E12; f_equal; lia|].
    split; [rewrite E8; f_equal; lia|].
    split; [rewrite E9; f_equal; lia|].
    split; [rewrite E18; f_equal; lia|].
    split; [rewrite E19; f_equal; lia|].
    split; [rewrite E21; f_equal; lia|].
    split; [rewrite E22; f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia|].
    split; [rb_reg_frame|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rt_cellsA_agree; [exact RTC | exact AGa |];
      intros ? Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hx; unfold rb_hide in IZ1;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia|].
    unfold rb_inv, rb_fr, RB_FALL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_weaken; [exact AGa | intros ? Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in *; lia]|].
    split; [intros ? Hx; repeat apply wb_grows_pt; exact Hx|].
    split; [repeat (apply mem_inv_wb;
              [| intros ? Hx; repeat apply wb_grows_pt; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx;
                 first [apply MK; lia | apply MZ'; lia]
               | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
      exact MI0|].
    split.
    1: repeat match goal with |- _ /\ _ => split end.
    9: cell_wb.
    8: cell_wb.
    7: cell_wb.
    6: cell_wb.
    5: cell_wb.
    4: cell_wb.
    3: cell_wb.
    2: cell_wb.
    1: cell_wb.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CNI]|].
    split; [first [cell_wb
      | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.cell_mod OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ 4%nat);
        [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; lia
        | change (8 * Z.of_nat 4) with 32; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_mod; f_equal; lia]]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CTO]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CAD].
Qed.

(** len > 0, step b: the __asan_memcpy(buf, next_in, len) call (DeflKitF6a.call_amc6aF's pattern) *)
Lemma rbw_mc : 0 < L -> forall (R : bvmap 5 word) (M : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 168) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (usp + -80) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw next_in -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M -> rb_inv M next_in (avail - L) total adler ->
  exists (R' : bvmap 5 word) (M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 168)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (usp + -80)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_mem_clob = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r)
    /\ rb_inv M' next_in (avail - L) total adler
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs.
Proof using AZ BAD BAV BNI BSZ BTO BWR H47 HHI HLB HPOS HS1 HS63 HSTZ HT1 HWW HZW IZ1 IZ2 MEMCPY MSTK RI RK RPOS SSTK.   (*            pinned (           ), the Section names this proof uses *)
  intros LP R M Q1 Q2 Q10 Q11 Q12 RTM (AG & GR & MI & FR & C0 & C8 & C16 & C96).
  destruct (HPOS LP) as (RIN & NI1 & NI2 & BU1 & BU2 & DBN & DBS & DNS & DBW & DBG & DBV & DBK & DNK & MB & SHN & SHBf
                         & AWN & AWB & AMB).
  destruct (RPOS LP) as (RN & RB & WN & WB).
  pose proof (rb_fall_nogap LP) as NG.
  clear HPOS RPOS HCAN.
  hide_all.
  pose proof MSTK as MK. unfold mapped in MK, MB.
  pose proof HHI as HH'. unfold RB_STK6A, RB_FR6A, AM_STK, HIGHMEM_LO in HH'.
  pose proof HS63 as HS63'. unfold RB_ZS6A in HS63'.
  (* the input: m0's bytes, outside RB_FALL *)
  assert (RDN : rdn s6a_segs M (zw next_in) (length bs) = Some bs).
  { rewrite (rdn_agree_out s6a_segs RB_FALL m0 M next_in (length bs) AG); [exact RIN | | lia | lia].
    intros x Hx Hin. unfold RB_FALL in Hin. cbn [in_franges] in Hin. unfold rb_hide in DBN, DNS, DNK.
    unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia. }
  (* the shadow facts: RB_FALL holds client bytes only *)
  assert (SK0 : shz0 s6a_segs M (usp - RB_STK6A) RB_STK6A).
  { unfold stk_shz0 in SSTK. eapply shz0_agree; [exact AG | | exact SSTK].
    apply DeflKitA6a.nogap_apart_shadow; [exact NG | | |]; unfold RB_STK6A, RB_FR6A, AM_STK, HIGHMEM_LO in *; lia. }
  assert (HSW : stk_shz0 s6a_segs M (usp + -80) AM_STK).
  { unfold stk_shz0. eapply DeflKitA6a.shz0_sub; [exact SK0 | | | |];
      unfold RB_STK6A, RB_FR6A, AM_STK, HIGHMEM_LO in *; lia. }
  assert (SHN' : shz s6a_segs M next_in L).
  { eapply shz_agree; [lia | lia | exact AG | | exact SHN].
    apply DeflKitA6a.nogap_apart_shadow; [exact NG | lia | lia |].
    destruct AWN as (AN & _). unfold amem_rng, SHB, HIGHMEM_LO in AN. lia. }
  assert (SHB' : shz s6a_segs M buf L).
  { eapply shz_agree; [lia | lia | exact AG | | exact SHBf].
    apply DeflKitA6a.nogap_apart_shadow; [exact NG | lia | lia |].
    destruct AWB as (AN & _). unfold amem_rng, SHB, HIGHMEM_LO in AN. lia. }
  destruct (MEMCPY RNG M R buf next_in (length bs) bs (zw (A6A_READ_BUF + 168)) (usp + -80)
              RDN ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite HLB; exact DBN)
              ltac:(intros x Hx; apply GR; apply MB; lia)
              ltac:(intros _; rewrite HLB; split; [exact SHN' | split; [exact SHB' | split;
                      [apply (asan_win_growB m0); [exact GR | exact AWN]
                      | apply (asan_win_growB m0); [exact GR | exact AWB]]]])
              RTM MI ltac:(unfold RB_STK6A, RB_FR6A, AM_STK in *; lia) ltac:(lia) HSW
              ltac:(intros x Hx; apply GR; apply MK; unfold RB_STK6A, RB_FR6A, AM_STK in *; lia)
              ltac:(rewrite HLB; unfold rb_hide in DBK; unfold RB_STK6A, RB_FR6A, AM_STK in *; lia)
              ltac:(rewrite HLB; unfold rb_hide in DNK; unfold RB_STK6A, RB_FR6A, AM_STK in *; lia)
              ltac:(apply ret_ok_even; vm_compute; reflexivity)
              Q1 Q2 Q10 Q11 ltac:(rewrite HLB; exact Q12)
              RI ltac:(eapply rng_sub; [exact RK | unfold RB_STK6A, RB_FR6A, AM_STK; lia
                                       | unfold RB_STK6A, RB_FR6A, AM_STK; lia])
              ltac:(rewrite HLB; exact RN) ltac:(rewrite HLB; exact RB)
              ltac:(intros _; rewrite HLB; split; [exact WN | exact WB]))
    as (R' & M' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms
    by (apply bv_eq; reflexivity).
  (* the window's shadow is zero before the copy (the copy writes client bytes) and after: only the window changed *)
  assert (AGw : agree_out [(buf, Z.of_nat (length bs))] M (wbytes M (zw buf) bs))
    by (apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]).
  assert (HSW0 : stk_shz0 s6a_segs (wbytes M (zw buf) bs) (usp + -80) AM_STK).
  { unfold stk_shz0 in HSW |- *. eapply shz0_agree; [exact AGw | | exact HSW].
    apply DeflKitA6a.nogap_apart_shadow.
    - intros x [Hx|[]]. apply NG. unfold RB_FALL. cbn [in_franges]. left. lia.
    - unfold AM_STK. lia.
    - unfold AM_STK. lia.
    - unfold AM_STK. lia. }
  pose proof (DeflKitA6a.stk_out_tighten _ _ (usp + -80) AM_STK Hag HSW0 HSW'
                ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) ltac:(lia))
    as AGt.
  assert (AGc : agree_out [(buf, L); (usp - RB_STK6A, AM_STK)] M M').
  { apply (agree_out_trans _ M (wbytes M (zw buf) bs) M').
    - eapply agree_out_weaken; [exact AGw | intros x Hx; cbn [in_franges] in *; lia].
    - eapply agree_out_weaken; [exact AGt | intros x Hx; cbn [in_franges] in *; unfold RB_STK6A, RB_FR6A in *; lia]. }
  exists R', M'. split; [exact Hms|]. split; [exact R2|]. split; [exact Hfr|].
  split.
  - unfold rb_inv. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    + apply (agree_out_trans _ m0 M M'); [exact AG|].
      eapply agree_out_weaken; [exact AGc | intros x Hx; unfold RB_FALL, RB_STK6A, RB_FR6A, AM_STK in Hx |- *;
                                             cbn [in_franges] in Hx |- *; lia].
    + intros x Hx. apply HGR'. apply GR. exact Hx.
    + exact HMI'.
    + apply (rb_fr_agree _ M M' AGc); [| exact FR].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in DBK. unfold RB_STK6A, RB_FR6A, AM_STK in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C0].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in DBS, HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C8].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in DBS, HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C16].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in DBS, HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C96].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in DBS, HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
  - rewrite (rdn_agree_out s6a_segs _ _ _ buf (length bs) AGt).
    + apply rdn_wbytes_hit. rewrite u_zw_small by lia. lia.
    + intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in DBK. unfold RB_STK6A, RB_FR6A, AM_STK in *. lia.
    + lia.
    + lia.
Qed.

(* ------------------------------------------------------------------------------------------------------------- *)
(*                    the walk behind the copy, and r5's avail_in of 2 ^ 31 and more.  Listing: both-patched.dis
   e786d02d l.107622-      ; paths by the filed b4_skel2 90e16736 / b4_path5 3f31b197 (the folders                       <site>):
   b1 / b2 / b0 from +0xa8 (f_read_buf+0xa8), c1 from +0x118 (f_read_buf+0x118), d2 from +0x14c (f_read_buf+0x14c), the tail from +0x158
   (f_read_buf+0x158) to the return. *)

Lemma rb_len_bd : 0 <= L < 2 ^ 31 /\ L <= avail /\ L <= size.
Proof using BAV BSZ.   (*            pinned (           ), the Section names this proof uses *)
  pose proof BAV as A. pose proof BSZ as B. clear - A B. unfold rb_len6a.
  destruct (Z.ltb_spec avail size) as [T|T]; lia.
Qed.

(* the registers the len > 0 path holds across its calls: sp the frame, s0 strm, s1 and s3 len, s2 buf, s5 the
   shadow base, s6 the stream's shadow address *)
Definition rb_regs (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (usp + -80) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm / 2 ^ 3 + 2147450880).

(** what every memory M of the len > 0 path keeps of m0's facts: M differs from m0 inside RB_FALL only, and RB_FALL
    holds client bytes, apart from the image's two shadow-base cells, from the state's cell and from the wrap cell *)
Lemma rb_facts : 0 < L -> forall M : word -> option byte, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out RB_FALL m0 M ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (usp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M strm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (state + 48) 4
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M buf L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (strm + 56) 8 state /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (state + 48) 4 wrap.
Proof using AW AZ CKT CST CWR H47 HHI HPOS HS1 HS63 HSTZ HT1 HT63 HWW HZW IZ1 IZ2 SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  intros LP M AG.
  destruct (HPOS LP) as (RIN & NI1 & NI2 & BU1 & BU2 & DBN & DBS & DNS & DBW & DBG & DBV & DBK & DNK & MB & SHN & SHBf
                         & AWN & AWB & AMB).
  pose proof (rb_fall_nogap LP) as NG.
  clear HPOS RPOS HCAN. hide_all.
  pose proof HHI as HH'. unfold RB_STK6A, RB_FR6A, AM_STK, HIGHMEM_LO in HH'.
  pose proof HS63 as HS63'. unfold RB_ZS6A in HS63'.
  pose proof AZ as AZ'. unfold amem_rng, SHB, HIGHMEM_LO, RB_ZS6A in AZ'.
  pose proof AW as AW'. unfold amem_rng, SHB, HIGHMEM_LO in AW'.
  pose proof AMB as AMB'. unfold amem_rng, SHB, HIGHMEM_LO in AMB'.
  split.
  { unfold stk_shz0 in SSTK. eapply shz0_agree; [exact AG | | exact SSTK].
    apply DeflKitA6a.nogap_apart_shadow; [exact NG | | |]; clear - HH' H47; unfold RB_STK6A, RB_FR6A, AM_STK; lia. }
  split.
  { eapply shz0_agree; [exact AG | | exact SZ0].
    apply DeflKitA6a.nogap_apart_shadow; [exact NG | | |]; clear - HS1 AZ'; unfold RB_ZS6A; lia. }
  split.
  { eapply shz0_agree; [exact AG | | exact SW0].
    apply DeflKitA6a.nogap_apart_shadow; [exact NG | | |]; clear - HT1 AW'; lia. }
  split.
  { eapply shz_agree; [clear - BU1 LP; lia | clear - BU1 LP; lia | exact AG | | exact SHBf].
    apply DeflKitA6a.nogap_apart_shadow; [exact NG | | |]; clear - BU1 LP AMB'; lia. }
  split.
  { destruct SHB0 as [G V].
    split; eapply DeflKitA6a.rw_cells_eq_on; [exact G | | exact V | ];
      (intros x Hx; first [apply AG | symmetry; apply AG]; intro Hin;
       lazymatch type of Hx with context [Z.of_nat ?n] =>
         let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in Hx end;
       unfold RB_FALL in Hin; cbn [in_franges] in Hin; unfold rb_hide in DBG, DBV, IZ1, IZ2;
       clear - Hx Hin DBG DBV IZ1 IZ2 HH';
       unfold A_SHGOT, A_SHVAR, RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *; lia). }
  split.
  { destruct CKT as (T1 & T2 & T3). unfold ck_tabs_shz0.
    split; [|split]; (eapply shz0_agree; [exact AG | | eassumption]);
      (apply DeflKitA6a.nogap_apart_shadow; [exact NG | | |]; clear; lia). }
  split.
  { eapply cell_agree_out; [exact AG | | clear - HS1; lia | clear - HS63'; lia | exact CST].
    intros x Hx Hin. unfold RB_FALL in Hin. cbn [in_franges] in Hin. unfold rb_hide in DBS, HZW.
    clear - Hx Hin DBS HZW. unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia. }
  { eapply cell_agree_out; [exact AG | | clear - HT1; lia | clear - HT63; lia | exact CWR].
    intros x Hx Hin. unfold RB_FALL in Hin. cbn [in_franges] in Hin. unfold rb_hide in DBW, HSTZ, HWW.
    clear - Hx Hin DBW HSTZ HWW. unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia. }
Qed.

(** len > 0, behind the copy (+0xa8): the state pointer and state->wrap are read (the UBSan null and alignment
    checks on the state pointer pass by the premises), then by wrap: adler32 (run b1), crc32 (run b2), or neither
    (run b0, straight to +0x158).  No store. *)
Local Ltac b_ctx :=
  clear HPOS RPOS HCAN HSTZ HWW IZ1 IZ2; apply rb_hide_intro in HZW;
  pose proof AZ as AZ'; pose proof AW as AW'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng in AZ', AW';
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.

Local Ltac b_regs Hfr :=
  unfold rb_regs; repeat match goal with |- _ /\ _ => split end; rb_regback.

Lemma rbw_b1 : 0 < L -> wrap = 1 -> forall (R : bvmap 5 word) (M : word -> option byte),
  rb_regs R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out RB_FALL m0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (strm + 96) 8 adler ->
  exists R' : bvmap 5 word,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 168)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_adler32) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 280) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw adler /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880)
    /\ rb_regs R'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 20; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r).
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CKT CST CWR H47 HHI HPOS HS1 HS63 HS8 HSTZ HT1 HT63 HT8 HWW HZW IZ1 IZ2 RW RWs RZ RZs SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  intros LP W1 R M (Q2 & Q8 & Q9 & Q18 & Q19 & Q21 & Q22) AG CAM.
  destruct (HPOS LP) as (_ & _ & _ & BU1 & BU2 & _).
  destruct (rb_facts LP M AG) as (_ & SZM & SWM & _ & _ & _ & CSM & CWM).
  pose proof rb_len_bd as (LB & _ & _).
  unfold cell in CSM, CWM, CAM.
  b_ctx.
  replace (zw (A6A_READ_BUF + 168)) with ((waddr! (AddrAU.f_read_buf + 0xa8)) : word) by (apply bv_eq; reflexivity).
  run_open 60%nat [false; false; false; false; false; false; false]
      [RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 41); RVal (ELit 0); RVal (EVar 42)]
      [(2, EAdd (EVar 33) (ELit (-80))); (8, EVar 32); (9, EVar 39); (18, EVar 35); (19, EVar 39);
       (21, ELit 2147450880); (22, EAdd (EShr (EVar 32) 3) (ELit 2147450880))]
      [strm; usp; 0; buf; 0; 0; 0; L; state; wrap; adler] NoVals.
  (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (4) *)
  6: acc_open.
  9-11: (try symexF_acc).
  6-8: (try symexF_acc).
  (* ob_acc: 6 goals, bulk 1.74 s, about 0.29 s each *)
  5: ob_rg.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: sc_open.
  7-13: symex_auto.
  1-6: symex_auto.
  (* ob_sc: 13 goals, bulk 1.82 s, about 0.14 s each *)
  4: rb_post. 3: rb_post. 2: rb_post. 1: rb_post.
  symex_reg HR (1%bv : reg) as E1; symex_reg HR (10%bv : reg) as E10; symex_reg HR (11%bv : reg) as E11;
  symex_reg HR (12%bv : reg) as E12; symex_reg HR (20%bv : reg) as E20; symex_reg HR (23%bv : reg) as E23.
  lazymatch type of Hms with mstepsF _ _ _ (mkst ?R' _ _ _) => exists R' end.
  split; [exact Hms|].
  split; [rewrite E1; apply bv_eq; vm_compute; reflexivity|].
  split; [rewrite E10; first [reflexivity | f_equal; lia]|].
  split; [rewrite E11; first [reflexivity | f_equal; lia]|].
  split; [rewrite E12; first [reflexivity | f_equal; lia]|].
  split; [rewrite E20; first [reflexivity | f_equal; lia]|].
  split; [rewrite E23; f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia|].
  split; [b_regs Hfr | rb_reg_frame].
Qed.

Lemma rbw_b2 : 0 < L -> wrap = 2 -> forall (R : bvmap 5 word) (M : word -> option byte),
  rb_regs R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out RB_FALL m0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (strm + 96) 8 adler ->
  exists R' : bvmap 5 word,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 168)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 332) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw adler /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880)
    /\ rb_regs R'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 20; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r).
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CKT CST CWR H47 HHI HPOS HS1 HS63 HS8 HSTZ HT1 HT63 HT8 HWW HZW IZ1 IZ2 RW RWs RZ RZs SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  intros LP W2 R M (Q2 & Q8 & Q9 & Q18 & Q19 & Q21 & Q22) AG CAM.
  destruct (HPOS LP) as (_ & _ & _ & BU1 & BU2 & _).
  destruct (rb_facts LP M AG) as (_ & SZM & SWM & _ & _ & _ & CSM & CWM).
  pose proof rb_len_bd as (LB & _ & _).
  unfold cell in CSM, CWM, CAM.
  b_ctx.
  replace (zw (A6A_READ_BUF + 168)) with ((waddr! (AddrAU.f_read_buf + 0xa8)) : word) by (apply bv_eq; reflexivity).
  run_open 60%nat [false; false; false; false; true; false]
      [RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 41); RVal (ELit 0); RVal (EVar 42)]
      [(2, EAdd (EVar 33) (ELit (-80))); (8, EVar 32); (9, EVar 39); (18, EVar 35); (19, EVar 39);
       (21, ELit 2147450880); (22, EAdd (EShr (EVar 32) 3) (ELit 2147450880))]
      [strm; usp; 0; buf; 0; 0; 0; L; state; wrap; adler] NoVals.
  (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (4) *)
  6: acc_open.
  9-11: (try symexF_acc).
  6-8: (try symexF_acc).
  (* ob_acc: 6 goals, bulk 1.78 s, about 0.30 s each *)
  5: ob_rg.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: sc_open.
  7-12: symex_auto.
  1-6: symex_auto.
  (* ob_sc: 12 goals, bulk 1.73 s, about 0.14 s each *)
  4: rb_post. 3: rb_post. 2: rb_post. 1: rb_post.
  symex_reg HR (1%bv : reg) as E1; symex_reg HR (10%bv : reg) as E10; symex_reg HR (11%bv : reg) as E11;
  symex_reg HR (12%bv : reg) as E12; symex_reg HR (20%bv : reg) as E20; symex_reg HR (23%bv : reg) as E23.
  lazymatch type of Hms with mstepsF _ _ _ (mkst ?R' _ _ _) => exists R' end.
  split; [exact Hms|].
  split; [rewrite E1; apply bv_eq; vm_compute; reflexivity|].
  split; [rewrite E10; first [reflexivity | f_equal; lia]|].
  split; [rewrite E11; first [reflexivity | f_equal; lia]|].
  split; [rewrite E12; first [reflexivity | f_equal; lia]|].
  split; [rewrite E20; first [reflexivity | f_equal; lia]|].
  split; [rewrite E23; f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia|].
  split; [b_regs Hfr | rb_reg_frame].
Qed.

Lemma rbw_b0 : 0 < L -> wrap <> 1 -> wrap <> 2 -> forall (R : bvmap 5 word) (M : word -> option byte),
  rb_regs R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out RB_FALL m0 M ->
  exists R' : bvmap 5 word,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 168)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 344)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ rb_regs R'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r).
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CKT CST CWR H47 HHI HPOS HS1 HS63 HS8 HSTZ HT1 HT63 HT8 HWW HZW IZ1 IZ2 RW RWs RZ RZs SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  intros LP W1 W2 R M (Q2 & Q8 & Q9 & Q18 & Q19 & Q21 & Q22) AG.
  destruct (HPOS LP) as (_ & _ & _ & BU1 & BU2 & _).
  destruct (rb_facts LP M AG) as (_ & SZM & SWM & _ & _ & _ & CSM & CWM).
  pose proof rb_len_bd as (LB & _ & _).
  unfold cell in CSM, CWM.
  b_ctx.
  replace (zw (A6A_READ_BUF + 168)) with ((waddr! (AddrAU.f_read_buf + 0xa8)) : word) by (apply bv_eq; reflexivity).
  replace (zw (A6A_READ_BUF + 344)) with ((waddr! (AddrAU.f_read_buf + 0x158)) : word) by (apply bv_eq; reflexivity).
  run_open 60%nat [false; false; false; false; false; true]
      [RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 41)]
      [(2, EAdd (EVar 33) (ELit (-80))); (8, EVar 32); (9, EVar 39); (18, EVar 35); (19, EVar 39);
       (21, ELit 2147450880); (22, EAdd (EShr (EVar 32) 3) (ELit 2147450880))]
      [strm; usp; 0; buf; 0; 0; 0; L; state; wrap] NoVals.
  (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (3) *)
  6: ob_acc.
  5: ob_rg.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  3: rb_post. 2: rb_post. 1: rb_post.
  lazymatch type of Hms with mstepsF _ _ _ (mkst ?R' _ _ _) => exists R' end.
  split; [exact Hms|].
  split; [b_regs Hfr | rb_reg_frame].
Qed.

(** the checksum calls (D6A/FillWinF6aR.rb_adlerA's pattern): only the callee's window below the frame changes *)
Lemma rbw_ad : 0 < L -> wrap = 1 -> forall (R : bvmap 5 word) (M : word -> option byte) (nin av tot : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 280) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (usp + -80) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw adler -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L ->
  rb_inv M nin av tot adler -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs ->
  exists (R' : bvmap 5 word) (M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_adler32) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 280)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.adler32_z_spec adler buf bs)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_clob6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r)
    /\ rb_inv M' nin av tot adler /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs.
Proof using ADLER AW AZ BAD BAV BNI BSZ BTO BWR CKT CST CWR H47 HCAN HHI HLB HPOS HS1 HS63 HSTZ HT1 HT63 HWW HZW IZ1 IZ2 MSTK RI RK RPOS SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  intros LP W1 R M nin av tot Q1 Q2 Q10 Q11 Q12 (AG & GR & MI & FR & C0 & C8 & C16 & C96) RDB.
  destruct (HPOS LP) as (RIN & NI1 & NI2 & BU1 & BU2 & DBN & DBS & DNS & DBW & DBG & DBV & DBK & DNK & MB & SHN & SHBf
                         & AWN & AWB & AMB).
  destruct (RPOS LP) as (RN & RB & WN & WB).
  destruct (rb_facts LP M AG) as (SK0 & _ & _ & SHBM & SBM & _ & _ & _).
  pose proof (HCAN W1) as CAN.
  pose proof rb_len_bd as (LB & _ & _).
  clear HPOS RPOS HCAN.
  hide_all.
  pose proof MSTK as MK. unfold mapped in MK.
  pose proof HHI as HH'. unfold RB_STK6A, RB_FR6A, AM_STK, HIGHMEM_LO in HH'.
  pose proof HS63 as HS63'. unfold RB_ZS6A in HS63'.
  assert (HSW : stk_shz0 s6a_segs M (usp + -80) ADLER_FR6A).
  { unfold stk_shz0. eapply DeflKitA6a.shz0_sub; [exact SK0 | | | |];
      unfold RB_STK6A, RB_FR6A, AM_STK, ADLER_FR6A, HIGHMEM_LO in *; lia. }
  destruct (ADLER RNG M R adler buf bs (usp + -80) (zw (A6A_READ_BUF + 280)) RDB BAD CAN BU1
              ltac:(rewrite HLB; lia)
              ltac:(unfold HIGHMEM_LO, ADLER_FR6A; lia) ltac:(lia)
              ltac:(intros x Hx; apply GR; apply MK; unfold RB_STK6A, RB_FR6A, AM_STK, ADLER_FR6A in *; lia)
              ltac:(rewrite HLB; exact AMB)
              ltac:(rewrite HLB; unfold rb_hide in DBK; unfold RB_STK6A, RB_FR6A, AM_STK, ADLER_FR6A in *; lia)
              MI SBM HSW
              ltac:(intros _; rewrite HLB; exact SHBM)
              ltac:(apply ret_ok_even; vm_compute; reflexivity)
              Q1 Q2 Q10 Q11 ltac:(rewrite HLB; exact Q12)
              RI ltac:(eapply rng_sub; [exact RK | unfold RB_STK6A, RB_FR6A, AM_STK, ADLER_FR6A; lia
                                       | unfold RB_STK6A, RB_FR6A, AM_STK, ADLER_FR6A; lia])
              ltac:(rewrite HLB; exact RB)
              ltac:(intros _; rewrite HLB; exact WB))
    as (R' & M' & Hms & R10 & R2 & Hfr & Hag & HGR' & HMI' & HSW').
  replace (zw A6A_ADLER32) with ((waddr! AddrAU.f_adler32) : word) in Hms by (apply bv_eq; reflexivity).
  pose proof (DeflKitA6a.stk_out_tighten _ _ (usp + -80) ADLER_FR6A Hag HSW HSW'
                ltac:(unfold ADLER_FR6A; lia) ltac:(unfold ADLER_FR6A; lia) ltac:(lia))
    as AGt.
  assert (AGc : agree_out [(usp - RB_STK6A, AM_STK)] M M').
  { eapply agree_out_weaken; [exact AGt|].
    intros x Hx; cbn [in_franges] in *; unfold RB_STK6A, RB_FR6A, AM_STK, ADLER_FR6A in *; lia. }
  exists R', M'. split; [exact Hms|]. split; [exact R10|]. split; [exact Hfr|].
  split.
  - unfold rb_inv. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    + apply (agree_out_trans _ m0 M M'); [exact AG|].
      eapply agree_out_weaken; [exact AGc | intros x Hx; unfold RB_FALL, RB_STK6A, RB_FR6A, AM_STK in Hx |- *;
                                             cbn [in_franges] in Hx |- *; lia].
    + intros x Hx. apply HGR'. apply GR. exact Hx.
    + exact HMI'.
    + apply (rb_fr_agree _ M M' AGc); [| exact FR].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold RB_STK6A, RB_FR6A, AM_STK in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C0].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C8].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C16].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C96].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
  - rewrite (rdn_agree_out s6a_segs _ M M' buf (length bs) AGc).
    + exact RDB.
    + intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in DBK. unfold RB_STK6A, RB_FR6A, AM_STK in *. lia.
    + lia.
    + lia.
Qed.

Lemma rbw_cr : 0 < L -> wrap = 2 -> forall (R : bvmap 5 word) (M : word -> option byte) (nin av tot : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 332) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (usp + -80) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw adler -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L ->
  rb_inv M nin av tot adler -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs ->
  exists (R' : bvmap 5 word) (M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 332)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.crc32_upd adler (map (fun b : byte => bv_unsigned b) bs))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_clob6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r)
    /\ rb_inv M' nin av tot adler /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs.
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CKT CRC CST CWR H47 HHI HLB HPOS HS1 HS63 HSTZ HT1 HT63 HWW HZW IZ1 IZ2 MSTK RCK RI RK RPOS SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  intros LP W2 R M nin av tot Q1 Q2 Q10 Q11 Q12 (AG & GR & MI & FR & C0 & C8 & C16 & C96) RDB.
  destruct (HPOS LP) as (RIN & NI1 & NI2 & BU1 & BU2 & DBN & DBS & DNS & DBW & DBG & DBV & DBK & DNK & MB & SHN & SHBf
                         & AWN & AWB & AMB).
  destruct (RPOS LP) as (RN & RB & WN & WB).
  destruct (rb_facts LP M AG) as (SK0 & _ & _ & SHBM & SBM & CKM & _ & _).
  pose proof rb_len_bd as (LB & _ & _).
  clear HPOS RPOS HCAN.
  hide_all.
  pose proof MSTK as MK. unfold mapped in MK.
  pose proof HHI as HH'. unfold RB_STK6A, RB_FR6A, AM_STK, HIGHMEM_LO in HH'.
  pose proof HS63 as HS63'. unfold RB_ZS6A in HS63'.
  assert (HSW : stk_shz0 s6a_segs M (usp + -80) CRC_FR6A).
  { unfold stk_shz0. eapply DeflKitA6a.shz0_sub; [exact SK0 | | | |];
      unfold RB_STK6A, RB_FR6A, AM_STK, CRC_FR6A, HIGHMEM_LO in *; lia. }
  destruct (CRC RNG M R adler buf bs (usp + -80) (zw (A6A_READ_BUF + 332)) RDB BAD BU1
              ltac:(rewrite HLB; lia)
              ltac:(unfold HIGHMEM_LO, CRC_FR6A; lia) ltac:(lia)
              ltac:(intros x Hx; apply GR; apply MK; unfold RB_STK6A, RB_FR6A, AM_STK, CRC_FR6A in *; lia)
              ltac:(rewrite HLB; exact AMB)
              ltac:(rewrite HLB; unfold rb_hide in DBK; unfold RB_STK6A, RB_FR6A, AM_STK, CRC_FR6A in *; lia)
              MI SBM CKM HSW
              ltac:(intros _; rewrite HLB; exact SHBM)
              ltac:(apply ret_ok_even; vm_compute; reflexivity)
              Q1 Q2 Q10 Q11 ltac:(rewrite HLB; exact Q12)
              RI ltac:(eapply rng_sub; [exact RK | unfold RB_STK6A, RB_FR6A, AM_STK, CRC_FR6A; lia
                                       | unfold RB_STK6A, RB_FR6A, AM_STK, CRC_FR6A; lia])
              ltac:(rewrite HLB; exact RB)
              ltac:(intros _; rewrite HLB; exact WB) RCK)
    as (R' & M' & Hms & R10 & R2 & Hfr & Hag & HGR' & HMI' & HSW').
  replace (zw A6A_CRC32) with ((waddr! AddrAU.f_crc32) : word) in Hms by (apply bv_eq; reflexivity).
  pose proof (DeflKitA6a.stk_out_tighten _ _ (usp + -80) CRC_FR6A Hag HSW HSW'
                ltac:(unfold CRC_FR6A; lia) ltac:(unfold CRC_FR6A; lia) ltac:(lia))
    as AGt.
  assert (AGc : agree_out [(usp - RB_STK6A, AM_STK)] M M').
  { eapply agree_out_weaken; [exact AGt|].
    intros x Hx; cbn [in_franges] in *; unfold RB_STK6A, RB_FR6A, AM_STK, CRC_FR6A in *; lia. }
  exists R', M'. split; [exact Hms|]. split; [exact R10|]. split; [exact Hfr|].
  split.
  - unfold rb_inv. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    + apply (agree_out_trans _ m0 M M'); [exact AG|].
      eapply agree_out_weaken; [exact AGc | intros x Hx; unfold RB_FALL, RB_STK6A, RB_FR6A, AM_STK in Hx |- *;
                                             cbn [in_franges] in Hx |- *; lia].
    + intros x Hx. apply HGR'. apply GR. exact Hx.
    + exact HMI'.
    + apply (rb_fr_agree _ M M' AGc); [| exact FR].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold RB_STK6A, RB_FR6A, AM_STK in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C0].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C8].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C16].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
    + eapply cell_agree_out; [exact AGc | | lia | lia | exact C96].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in HZW.
      unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A in *. lia.
  - rewrite (rdn_agree_out s6a_segs _ M M' buf (length bs) AGc).
    + exact RDB.
    + intros x Hx Hin. cbn [in_franges] in Hin. unfold rb_hide in DBK. unfold RB_STK6A, RB_FR6A, AM_STK in *. lia.
    + lia.
    + lia.
Qed.

(** back from the checksum (run c1 from +0x118, run d2 from +0x14c): strm->adler := its answer; then +0x158 *)
Local Ltac c_ctx :=
  clear HPOS RPOS HCAN HSTZ HWW IZ1 IZ2;
  pose proof AZ as AZ'; pose proof AW as AW'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng in AZ', AW';
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.

Local Ltac c_fin R M ans Hms AG GR MI FR C0 C8 C16 Q10 MZM RDB DBS :=
  lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R' _ ?M' _) =>
    let AGw := fresh "AGw" in
    assert (AGw : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(strm + 96, 8)] M M')
      by (repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
                  [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                   | intros ? ?; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in *; lia]);
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl);
    exists R', M';
    split; [exact Hms|];
    split; [rb_reg_frame|];
    split;
    [ unfold rb_inv, RB_FALL;
      split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_trans _ m0 M M'); [exact AG|];
              eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_weaken; [exact AGw | intros ? Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in *; lia]|];
      split; [intros ? Hx; repeat apply wb_grows_pt; apply GR; exact Hx|];
      split; [repeat (apply mem_inv_wb;
                      [| intros ? Hx; repeat apply wb_grows_pt; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx; apply MZM; lia
                       | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
              exact MI|];
      split; [apply (rb_fr_agree _ M M' AGw); [| exact FR];
              intros ? Hx Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia|];
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGw | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact C0]|];
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGw | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact C8]|];
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGw | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact C16]|];
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.cell_mod OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ (strm + 96) 8%nat (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10)) ans);
        [cell_wbA
        | rewrite Q10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.u_zw; change (8 * Z.of_nat 8) with 64; rewrite Z.mod_mod by lia; reflexivity]
    | rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.rdn_agree_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ M M' buf (length bs) AGw);
        [exact RDB | intros ? Hx Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; unfold rb_hide in DBS; lia | lia | lia] ]
  end.

Lemma rbw_c1 : 0 < L -> forall (R : bvmap 5 word) (M : word -> option byte) (nin av tot ad ans : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ans -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880) ->
  rb_inv M nin av tot ad -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs ->
  exists (R' : bvmap 5 word) (M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 280)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 344)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r)
    /\ rb_inv M' nin av tot ans /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs.
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CKT CST CWR H47 HHI HLB HPOS HS1 HS63 HS8 HSTZ HT1 HT63 HWW HZW IZ1 IZ2 MZ RZ RZs SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  intros LP R M nin av tot ad ans Q10 Q20 Q23 (AG & GR & MI & FR & C0 & C8 & C16 & C96) RDB.
  destruct (HPOS LP) as (_ & _ & _ & BU1 & BU2 & _ & DBS & _).
  destruct (rb_facts LP M AG) as (_ & SZM & _).
  assert (Q10' : getr R 10 = zw (bv_unsigned (getr R 10))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr R 10)) as U10.
  apply rb_hide_intro in DBS.
  pose proof MZ as MZ'. unfold mapped in MZ'.
  assert (MZM : forall x : word, strm <= bv_unsigned x < strm + RB_ZS6A -> M x <> None)
    by (intros x Hx; apply GR; apply MZ'; exact Hx).
  pose proof HS63 as HS63'.
  c_ctx.
  replace (zw (A6A_READ_BUF + 280)) with ((waddr! (AddrAU.f_read_buf + 0x118)) : word) by (apply bv_eq; reflexivity).
  replace (zw (A6A_READ_BUF + 344)) with ((waddr! (AddrAU.f_read_buf + 0x158)) : word) by (apply bv_eq; reflexivity).
  run_open 20%nat [true] [RVal (ELit 0)]
      [(10, EVar 35); (20, EAdd (EVar 32) (ELit 96)); (23, EAdd (EShr (EAdd (EVar 32) (ELit 96)) 3) (ELit 2147450880))]
      [strm; usp; 0; bv_unsigned (getr R 10)] NoVals.
  (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (2) *)
  6: ob_acc.
  5: ob_rg.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  2: rb_post. 1: rb_post.
  c_fin R M ans Hms AG GR MI FR C0 C8 C16 Q10 MZM RDB DBS.
Qed.

Lemma rbw_d2 : 0 < L -> forall (R : bvmap 5 word) (M : word -> option byte) (nin av tot ad ans : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ans -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 96) / 2 ^ 3 + 2147450880) ->
  rb_inv M nin av tot ad -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs ->
  exists (R' : bvmap 5 word) (M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 332)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 344)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r)
    /\ rb_inv M' nin av tot ans /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs.
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CKT CST CWR H47 HHI HLB HPOS HS1 HS63 HS8 HSTZ HT1 HT63 HWW HZW IZ1 IZ2 MZ RZ RZs SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  intros LP R M nin av tot ad ans Q10 Q20 Q23 (AG & GR & MI & FR & C0 & C8 & C16 & C96) RDB.
  destruct (HPOS LP) as (_ & _ & _ & BU1 & BU2 & _ & DBS & _).
  destruct (rb_facts LP M AG) as (_ & SZM & _).
  assert (Q10' : getr R 10 = zw (bv_unsigned (getr R 10))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr R 10)) as U10.
  apply rb_hide_intro in DBS.
  pose proof MZ as MZ'. unfold mapped in MZ'.
  assert (MZM : forall x : word, strm <= bv_unsigned x < strm + RB_ZS6A -> M x <> None)
    by (intros x Hx; apply GR; apply MZ'; exact Hx).
  pose proof HS63 as HS63'.
  c_ctx.
  replace (zw (A6A_READ_BUF + 332)) with ((waddr! (AddrAU.f_read_buf + 0x14c)) : word) by (apply bv_eq; reflexivity).
  replace (zw (A6A_READ_BUF + 344)) with ((waddr! (AddrAU.f_read_buf + 0x158)) : word) by (apply bv_eq; reflexivity).
  run_open 20%nat [false] [RVal (ELit 0)]
      [(10, EVar 35); (20, EAdd (EVar 32) (ELit 96)); (23, EAdd (EShr (EAdd (EVar 32) (ELit 96)) 3) (ELit 2147450880))]
      [strm; usp; 0; bv_unsigned (getr R 10)] NoVals.
  (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (2) *)
  6: ob_acc.
  5: ob_rg.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  2: rb_post. 1: rb_post.
  c_fin R M ans Hms AG GR MI FR C0 C8 C16 Q10 MZM RDB DBS.
Qed.

(** the tail (+0x158 to the return): next_in += len (the UBSan pointer-overflow and null checks pass by the
    premises), total_in += len, a0 := len, the frame read back *)
Lemma rbw_tail : 0 < L -> forall (R : bvmap 5 word) (M : word -> option byte) (ad : Z),
  rb_regs R -> rb_inv M next_in (avail - L) total ad -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs ->
  exists (R' : bvmap 5 word) (M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 344)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' ra M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw usp
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out RB_FALL m0 M' /\ (forall x, m0 x <> None -> M' x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' strm 8 (next_in + L) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (strm + 8) 4 (avail - L)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (strm + 16) 8 ((total + L) mod 2 ^ 64) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (strm + 96) 8 ad
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs.
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CKT CST CWR H47 HHI HLB HPOS HS1 HS63 HS8 HSTZ HT1 HT63 HWW HZW IZ1 IZ2 MZ P1 RET RK RZ RZs SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  intros LP R M ad (Q2 & Q8 & Q9 & Q18 & Q19 & Q21 & Q22) (AG & GR & MI & FR & C0 & C8 & C16 & C96) RDB.
  destruct (HPOS LP) as (_ & NI1 & NI2 & BU1 & BU2 & _ & DBS & _).
  destruct (rb_facts LP M AG) as (_ & SZM & _).
  pose proof rb_len_bd as (LB & _ & _).
  destruct FR as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  rewrite P1 in F1.
  pose proof (u64_range ra) as URA.
  pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19.
  pose proof (u64_range (getr regs 20)) as U20. pose proof (u64_range (getr regs 21)) as U21.
  pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  apply rb_hide_intro in DBS.
  pose proof MZ as MZ'. unfold mapped in MZ'.
  assert (MZM : forall x : word, strm <= bv_unsigned x < strm + RB_ZS6A -> M x <> None)
    by (intros x Hx; apply GR; apply MZ'; exact Hx).
  pose proof C0 as RC0. pose proof C16 as RC16.
  unfold cell in RC0, RC16, F1, F2, F3, F4, F5, F6, F7, F8, F9.
  pose proof HS63 as HS63'.
  c_ctx.
  replace (zw (A6A_READ_BUF + 344)) with ((waddr! (AddrAU.f_read_buf + 0x158)) : word) by (apply bv_eq; reflexivity).
  run_open 60%nat [false; false; false; false; false; false]
      [RVal (ELit 0); RVal (EVar 38); RVal (ELit 0); RVal (EVar 43); RVal (EVar 36); RVal (EVar 44); RVal (EVar 45);
       RVal (EVar 46); RVal (EVar 47); RVal (EVar 48); RVal (EVar 49); RVal (EVar 50); RVal (EVar 51)]
      [(2, EAdd (EVar 33) (ELit (-80))); (8, EVar 32); (9, EVar 39); (19, EVar 39); (21, ELit 2147450880);
       (22, EAdd (EShr (EVar 32) 3) (ELit 2147450880))]
      [strm; usp; 0; 0; bv_unsigned ra; 0; next_in; L; 0; 0; 0; total; bv_unsigned (getr regs 8);
       bv_unsigned (getr regs 9); bv_unsigned (getr regs 18); bv_unsigned (getr regs 19);
       bv_unsigned (getr regs 20); bv_unsigned (getr regs 21); bv_unsigned (getr regs 22);
       bv_unsigned (getr regs 23)] NoVals.
  (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (6) *)
  6: acc_open.
  19-21: (try symexF_acc).
  16-18: (try symexF_acc).
  13-15: (try symexF_acc).
  10-12: (try symexF_acc).
  7-9: (try symexF_acc).
  6: (try symexF_acc).
  (* ob_acc: 16 goals, bulk 4.09 s, about 0.26 s each *)
  5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
      unfold rg_goal; cbn [fst snd]; symex_cbn;
      repeat match goal with |- context [Z.to_nat ?e] =>
        let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end).
  8-10: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  5-7: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  (* ob_rg: 6 goals, bulk 1.93 s, about 0.32 s each *)
  4: ob_fb.
  3: (cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I).
  28-44: symex_auto.
  11-27: symex_auto.
  3-10: symex_auto.
  (* ob_vb: 42 goals, bulk 2.38 s, about 0.06 s each *)
  2: ob_pins.
  1: sc_open.
  17-22: symex_auto.
  11-16: symex_auto.
  5-10: symex_auto.
  1-4: symex_auto.
  (* ob_sc: 22 goals, bulk 3.52 s, about 0.16 s each *)
  6: rb_post. 5: rb_post. 4: rb_post. 3: rb_post. 2: rb_post. 1: rb_post.
  symex_reg HR (1%bv : reg) as E1; symex_reg HR (2%bv : reg) as E2; symex_reg HR (10%bv : reg) as E10;
  symex_reg HR (8%bv : reg) as E8; symex_reg HR (9%bv : reg) as E9; symex_reg HR (18%bv : reg) as E18;
  symex_reg HR (19%bv : reg) as E19; symex_reg HR (20%bv : reg) as E20; symex_reg HR (21%bv : reg) as E21;
  symex_reg HR (22%bv : reg) as E22; symex_reg HR (23%bv : reg) as E23.
  lazymatch type of Hms with mstepsF _ _ _ (mkst ?R' _ ?M' _) =>
    assert (AGt : agree_out [(strm, 8); (strm + 16, 8)] M M')
      by (repeat (apply agree_out_wbytes;
                  [| lia | rewrite ?length_Z_to_le_bytes; lia
                   | intros ? ?; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in *; lia]);
          apply agree_out_refl);
    exists R', M'
  end.
  split; [exact Hms|].
  split; [rewrite E10; first [reflexivity | f_equal; lia]|].
  split; [rewrite E2; f_equal; lia|].
  split; [rewrite E1; symmetry; exact P1|].
  split; [exact E8|]. split; [exact E9|]. split; [exact E18|].
  split; [exact E19|]. split; [exact E20|]. split; [exact E21|].
  split; [exact E22|]. split; [exact E23|].
  split; [rb_reg_frame|].
  split; [apply (agree_out_trans _ m0 M _); [exact AG|];
          eapply agree_out_weaken; [exact AGt | intros ? Hx; unfold RB_FALL; cbn [in_franges] in *; lia]|].
  split; [intros ? Hx; repeat apply wb_grows_pt; apply GR; exact Hx|].
  split; [repeat (apply mem_inv_wb;
                  [| intros ? Hx; repeat apply wb_grows_pt; rewrite ?length_Z_to_le_bytes in Hx; apply MZM; lia
                   | lia | rewrite ?length_Z_to_le_bytes; lia]);
          exact MI|].
  split; [cell_wbA|].
  split; [cell_wbA|].
  split; [eapply (cell_mod s6a_segs _ (strm + 16) 8%nat _ ((total + L) mod 2 ^ 64));
          [apply cell_write_same; lia
          | change (8 * Z.of_nat 8) with 64; first [reflexivity | rewrite Z.mod_mod by lia; reflexivity]]|].
  split; [cell_wbA|].
  rewrite (rdn_agree_out s6a_segs _ M _ buf (length bs) AGt);
    [exact RDB | intros ? Hx Hin; cbn [in_franges] in Hin; unfold rb_hide in DBS; lia | lia | lia].
Qed.

(** r5 of the contract: avail_in of 2 ^ 31 and more.  `lw a3,0(a0)` (f_read_buf+0x5c) sign-extends it, so `bltu a3,a2`
    (f_read_buf+0x64) is not taken and len = size (size < 2 ^ 31 <= avail); `subw` / `sw` (f_read_buf+0x78, f_read_buf+0x80) store the low
    32 bits of avail - len.  The same paths as the draft's second cases, run with the bounds table rbVBh *)
Lemma rbw_zero_hi : 2 ^ 31 <= avail -> L = 0 ->
  exists (regs' : bvmap 5 word) (m1 : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF) m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs' ra m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw usp
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_CLOB6A = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out usp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A) m0 m1
    /\ (forall x, m0 x <> None -> m1 x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 usp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A.
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CAV H47 HHI HS1 HS63 HS8 HT1 HZW MI0 MSTK MZ P1 P10 P12 P2 RET RI RK RZ RZs SHB0 SSTK SZ0 bs.   (*            pinned (           ), the Section names this proof uses *)
  intros AVH L0. unfold rb_len6a in L0.
  pose proof (szwrap32_hi avail (conj AVH (proj2 BAV))) as SXA.
  clear HPOS RPOS HSTZ HWW IZ1 IZ2.
  assert (SZ0' : size = 0) by (revert L0; destruct (Z.ltb_spec avail size) as [T|T]; intros L0; lia).
  destruct (shbase_cells s6a_segs m0 SHB0) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs m0 (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs m0 (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof CAV as RAV. unfold cell in RAV.
  pose proof MSTK as MK. pose proof MZ as MZ'. unfold mapped in MK, MZ'.
  pose proof AZ as AZ'. pose proof AW as AW'. unfold amem_rng in AZ', AW'.
  unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A, HIGHMEM_LO, SHB in *.
  replace (zw A6A_READ_BUF) with ((waddr! AddrAU.f_read_buf) : word) by (apply bv_eq; reflexivity).
  runB_open rbVBh 60%nat [false; false; false; false; true]
      [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 37)]
      [(10, EVar 32); (2, EVar 33); (12, EVar 34)] [strm; usp; size; 0; 0; avail]
      NoVals.
  (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (4) *)
  6: acc_open.
  20-27: (try symexF_acc).
  12-19: (try symexF_acc).
  6-11: (try symexF_acc).
  (* ob_acc: 22 goals, bulk 2.65 s, about 0.12 s each *)
  5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
      unfold rg_goal; cbn [fst snd]; symex_cbn;
      repeat match goal with |- context [Z.to_nat ?e] =>
        let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end).
  15-17: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  12-14: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  9-11: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  6-8: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  5: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  (* ob_rg: 13 goals, bulk 3.54 s, about 0.27 s each *)
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  4: rb_post. 3: rb_post. 2: rb_post. 1: rb_post.
  (*               (helper): z_fin written out, one sentence per step *)
  symex_reg HR (1%bv : reg) as E1.
  symex_reg HR (2%bv : reg) as E2.
  symex_reg HR (10%bv : reg) as E10.
  symex_reg HR (8%bv : reg) as E8.
  symex_reg HR (9%bv : reg) as E9.
  symex_reg HR (18%bv : reg) as E18.
  symex_reg HR (19%bv : reg) as E19.
  symex_reg HR (20%bv : reg) as E20.
  symex_reg HR (21%bv : reg) as E21.
  symex_reg HR (22%bv : reg) as E22.
  symex_reg HR (23%bv : reg) as E23.
  lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      assert (AG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(usp - 4176, 4176)] m0 M)
            by (repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
                        [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                         | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
                apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl)
    end.
  lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      assert (GR1 : forall x, m0 x <> None -> M x <> None)
            by (intros x Hx; repeat apply wb_grows_pt; exact Hx)
    end.
  lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      assert (MI1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M)
            by (repeat (apply mem_inv_wb;
                        [| intros x Hx; repeat apply wb_grows_pt; apply MK; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx; lia
                         | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
                exact MI0)
    end.
  lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      exists R, M
    end.
  split; [rewrite <- P1; exact Hms|].
  split; [rewrite E10; f_equal; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a; destruct (Z.ltb_spec avail size); lia|].
  split; [rewrite E2; f_equal; lia|].
  split; [rb_reg_frame|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_weaken; [exact AG1 | intros x Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in *; lia]|].
  split; [exact GR1|].
  split; [exact MI1|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_agree; [exact AG1 | | exact SSTK].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.nogap_apart_shadow; [ | lia | lia | lia].
  intros x [Hx|[]]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; lia.
Qed.

Lemma rbw_zero : L = 0 ->
  exists (regs' : bvmap 5 word) (m1 : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF) m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs' ra m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw usp
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_CLOB6A = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out usp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A) m0 m1
    /\ (forall x, m0 x <> None -> m1 x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 usp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A.
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CAV H47 HHI HS1 HS63 HS8 HT1 HZW MI0 MSTK MZ P1 P10 P12 P2 RET RI RK RZ RZs SHB0 SSTK SZ0 bs.   (*            pinned (           ), the Section names this proof uses *)
  intros L0. destruct (Z_lt_dec avail (2 ^ 31)) as [A|A].
  - exact (rbw_zero_lo A L0).
  - exact (rbw_zero_hi (proj1 (Z.nlt_ge _ _) A) L0).
Qed.

Lemma rbw_a_hi : 2 ^ 31 <= avail -> 0 < L -> exists (R : bvmap 5 word) (M : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF) m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 168) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (usp + -80)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw next_in /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm / 2 ^ 3 + 2147450880)
  /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r RB_TCH = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M
  /\ rb_inv M next_in (avail - L) total adler.
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CAD CAV CNI CTO H47 HHI HPOS HS1 HS63 HS8 HT1 HZW IZ1 MI0 MSTK MZ P10 P11 P12 P2 RI RK RTC RZ RZs SHB0 SZ0 ra.   (*            pinned (           ), the Section names this proof uses *)
  intros AVH LP.
  destruct (HPOS LP) as (_ & _ & _ & BU1 & BU2 & _).
  pose proof (szwrap32_hi avail (conj AVH (proj2 BAV))) as SXA.
  assert (LV0 : size <= avail /\ L = size)
    by (clear - AVH BSZ BAV; unfold rb_len6a; destruct (Z.ltb_spec avail size); lia).
  clear HPOS RPOS HSTZ HWW IZ2 HCAN.
  apply rb_hide_intro in IZ1.
  destruct (shbase_cells s6a_segs m0 SHB0) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs m0 (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs m0 (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof CAV as RAV. unfold cell in RAV. pose proof CNI as RNI. unfold cell in RNI.
  pose proof MSTK as MK. pose proof MZ as MZ'. unfold mapped in MK, MZ'.
  pose proof AZ as AZ'. pose proof AW as AW'. unfold amem_rng in AZ', AW'.
  pose proof (u64_range ra) as URA.
  unfold RB_STK6A, RB_FR6A, AM_STK, RB_ZS6A, HIGHMEM_LO, SHB in *.
  replace (zw A6A_READ_BUF) with ((waddr! AddrAU.f_read_buf) : word) by (apply bv_eq; reflexivity).
  destruct LV0 as [T LV].
  runB_open rbVBh 80%nat [false; false; false; false; false; false; false]
      [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 38)]
      [(10, EVar 32); (2, EVar 33); (12, EVar 34); (11, EVar 35)]
      [strm; usp; size; buf; bv_unsigned ra; avail; next_in] NoVals.
  (*               (helper): the open-assert obligations, then runB's post step one sentence per goal (7) *)
  6: acc_open.
  18-22: (try symexF_acc).
  13-17: (try symexF_acc).
  8-12: (try symexF_acc).
  6-7: (try symexF_acc).
  (* ob_acc: 17 goals, bulk 3.14 s, about 0.18 s each *)
  5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
      unfold rg_goal; cbn [fst snd]; symex_cbn;
      repeat match goal with |- context [Z.to_nat ?e] =>
        let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end).
  17-19: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  14-16: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  11-13: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  8-10: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  5-7: (try (split; [lia|]); try (split; [lia|]); symex_auto).
  (* ob_rg: 15 goals, bulk 4.53 s, about 0.30 s each *)
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: sc_open.
  12-18: symex_auto.
  5-11: symex_auto.
  1-4: symex_auto.
  (* ob_sc: 18 goals, bulk 2.26 s, about 0.13 s each *)
  7: rb_post. 6: rb_post. 5: rb_post. 4: rb_post. 3: rb_post. 2: rb_post. 1: rb_post.
  (*               (helper): a_fin written out, one sentence per step *)
  symex_reg HR (1%bv : reg) as E1.
  symex_reg HR (2%bv : reg) as E2.
  symex_reg HR (8%bv : reg) as E8.
  symex_reg HR (9%bv : reg) as E9.
  symex_reg HR (10%bv : reg) as E10.
  symex_reg HR (11%bv : reg) as E11.
  symex_reg HR (12%bv : reg) as E12.
  symex_reg HR (18%bv : reg) as E18.
  symex_reg HR (19%bv : reg) as E19.
  symex_reg HR (21%bv : reg) as E21.
  symex_reg HR (22%bv : reg) as E22.
  lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      assert (AGa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(usp + -80, 80); (strm + 8, 4)] m0 M)
            by (repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
                        [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                         | intros ? ?; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in *; lia]);
                apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl)
    end.
  lazymatch type of Hms with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      exists R, M
    end.
  split; [exact Hms|].
  split; [rewrite E1; apply bv_eq; vm_compute; reflexivity|].
  split; [rewrite E2; f_equal; lia|].
  split; [rewrite E10; f_equal; lia|].
  split; [rewrite E11; f_equal; lia|].
  split; [rewrite E12; f_equal; lia|].
  split; [rewrite E8; f_equal; lia|].
  split; [rewrite E9; f_equal; lia|].
  split; [rewrite E18; f_equal; lia|].
  split; [rewrite E19; f_equal; lia|].
  split; [rewrite E21; f_equal; lia|].
  split; [rewrite E22; f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia|].
  split; [rb_reg_frame|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rt_cellsA_agree; [exact RTC | exact AGa |];
    intros ? Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hx; unfold rb_hide in IZ1;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia|].
  unfold rb_inv, rb_fr, RB_FALL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_weaken; [exact AGa | intros ? Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in *; lia]|].
  split; [intros ? Hx; repeat apply wb_grows_pt; exact Hx|].
  split; [repeat (apply mem_inv_wb;
            [| intros ? Hx; repeat apply wb_grows_pt; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx;
               first [apply MK; lia | apply MZ'; lia]
             | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]);
    exact MI0|].
  split.
  1: repeat match goal with |- _ /\ _ => split end.
  9: cell_wb.
  8: cell_wb.
  7: cell_wb.
  6: cell_wb.
  5: cell_wb.
  4: cell_wb.
  3: cell_wb.
  2: cell_wb.
  1: cell_wb.
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CNI]|].
  split; [first [cell_wb
    | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.cell_mod OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ 4%nat);
      [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; lia
      | change (8 * Z.of_nat 4) with 32; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_mod; f_equal; lia]]|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CTO]|].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact AGa | intros ? ? Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hin; lia | lia | lia | exact CAD].
Qed.

Lemma rbw_a : 0 < L -> exists (R : bvmap 5 word) (M : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF) m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF + 168) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (usp + -80)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw next_in /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm / 2 ^ 3 + 2147450880)
  /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r RB_TCH = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M
  /\ rb_inv M next_in (avail - L) total adler.
Proof using AW AZ BAD BAV BNI BSZ BTO BWR CAD CAV CNI CTO H47 HHI HPOS HS1 HS63 HS8 HT1 HZW IZ1 MI0 MSTK MZ P10 P11 P12 P2 RI RK RTC RZ RZs SHB0 SZ0 ra.   (*            pinned (           ), the Section names this proof uses *)
  intros LP. destruct (Z_lt_dec avail (2 ^ 31)) as [A|A].
  - exact (rbw_a_lo A LP).
  - exact (rbw_a_hi (proj1 (Z.nlt_ge _ _) A) LP).
Qed.

(** the len > 0 path whole: entry -> the copy -> the checksum by wrap -> the tail -> the return *)
Lemma rbw_pos : 0 < L -> exists (regs' : bvmap 5 word) (m1 : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF) m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs' ra m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw usp
  /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_CLOB6A = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 strm 8 (next_in + L) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (strm + 8) 4 (avail - L)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (strm + 16) 8 ((total + L) mod 2 ^ 64)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (strm + 96) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_adler6a wrap adler buf bs)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out RB_FALL m0 m1 /\ (forall x, m0 x <> None -> m1 x <> None)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1.
Proof using ADLER AW AZ BAD BAV BNI BSZ BTO BWR CAD CAV CKT CNI CRC CST CTO CWR H47 HCAN HHI HLB HPOS HS1 HS63 HS8 HSTZ HT1 HT63 HT8 HWW HZW IZ1 IZ2 MEMCPY MI0 MSTK MZ P1 P10 P11 P12 P2 RCK RET RI RK RPOS RTC RW RWs RZ RZs SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  intros LP.
  destruct (rbw_a LP) as (R1 & M1 & Hms1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A18 & A19 & A21 & A22 & Hfr1 & RT1
                          & INV1).
  destruct (rbw_mc LP R1 M1 A1 A2 A10 A11 A12 RT1 INV1) as (R2 & M2 & Hms2 & B2 & Hfr2 & INV2 & RDB2).
  assert (RG2 : rb_regs R2).
  { unfold rb_regs. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
  pose proof INV2 as (AG2 & GR2 & MI2 & FR2 & C0 & C8 & C16 & C96).
  assert (MID : exists (R5 : bvmap 5 word) (M5 : word -> option byte),
            mstepsF s6a_segs RNG (mkst R2 (zw (A6A_READ_BUF + 168)) M2 s6a_rom)
              (mkst R5 (zw (A6A_READ_BUF + 344)) M5 s6a_rom)
            /\ rb_regs R5
            /\ (forall r : reg, reg_in r RB_TCH = false -> getr R5 r = getr R2 r)
            /\ rb_inv M5 next_in (avail - L) total (rb_adler6a wrap adler buf bs)
            /\ rdn s6a_segs M5 (zw buf) (length bs) = Some bs).
  { destruct (Z.eq_dec wrap 1) as [W1|W1]; [|destruct (Z.eq_dec wrap 2) as [W2|W2]].
    - destruct (rbw_b1 LP W1 R2 M2 RG2 AG2 C96) as (R3 & Hms3 & D1 & D10 & D11 & D12 & D20 & D23 & RG3 & Hfr3).
      destruct (rbw_ad LP W1 R3 M2 next_in (avail - L) total D1 (proj1 RG3) D10 D11 D12 INV2 RDB2)
        as (R4 & M4 & Hms4 & F10 & Hfr4 & INV4 & RDB4).
      destruct (rbw_c1 LP R4 M4 next_in (avail - L) total adler (adler32_z_spec adler buf bs) F10
                  ltac:(rewrite (Hfr4 20%bv eq_refl); exact D20) ltac:(rewrite (Hfr4 23%bv eq_refl); exact D23)
                  INV4 RDB4)
        as (R5 & M5 & Hms5 & Hfr5 & INV5 & RDB5).
      exists R5, M5.
      split; [eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4 | exact Hms5]|].
      split; [unfold rb_regs in *; rewrite !Hfr5 by reflexivity; rewrite !Hfr4 by reflexivity; exact RG3|].
      split; [rb_reg_frame|].
      split; [unfold rb_adler6a; rewrite W1; exact INV5 | exact RDB5].
    - destruct (rbw_b2 LP W2 R2 M2 RG2 AG2 C96) as (R3 & Hms3 & D1 & D10 & D11 & D12 & D20 & D23 & RG3 & Hfr3).
      destruct (rbw_cr LP W2 R3 M2 next_in (avail - L) total D1 (proj1 RG3) D10 D11 D12 INV2 RDB2)
        as (R4 & M4 & Hms4 & F10 & Hfr4 & INV4 & RDB4).
      destruct (rbw_d2 LP R4 M4 next_in (avail - L) total adler
                  (crc32_upd adler (map (fun b : byte => bv_unsigned b) bs)) F10
                  ltac:(rewrite (Hfr4 20%bv eq_refl); exact D20) ltac:(rewrite (Hfr4 23%bv eq_refl); exact D23)
                  INV4 RDB4)
        as (R5 & M5 & Hms5 & Hfr5 & INV5 & RDB5).
      exists R5, M5.
      split; [eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4 | exact Hms5]|].
      split; [unfold rb_regs in *; rewrite !Hfr5 by reflexivity; rewrite !Hfr4 by reflexivity; exact RG3|].
      split; [rb_reg_frame|].
      split; [unfold rb_adler6a; rewrite W2; exact INV5 | exact RDB5].
    - destruct (rbw_b0 LP W1 W2 R2 M2 RG2 AG2) as (R5 & Hms5 & RG5 & Hfr5).
      exists R5, M2. split; [exact Hms5|]. split; [exact RG5|]. split; [rb_reg_frame|].
      split; [|exact RDB2].
      replace (rb_adler6a wrap adler buf bs) with adler; [exact INV2|].
      unfold rb_adler6a. destruct (Z.eqb_spec wrap 1) as [E1|E1]; [contradiction|].
      destruct (Z.eqb_spec wrap 2) as [E2|E2]; [contradiction | reflexivity]. }
  destruct MID as (R5 & M5 & Hms5 & RG5 & Hfr5 & INV5 & RDB5).
  destruct (rbw_tail LP R5 M5 (rb_adler6a wrap adler buf bs) RG5 INV5 RDB5)
    as (R6 & M6 & Hms6 & T10 & T2 & T1 & T8 & T9 & T18 & T19 & T20 & T21 & T22 & T23 & Hfr6 & AG6 & GR6 & MI6
        & K0 & K8 & K16 & K96 & RDB6).
  exists R6, M6.
  split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
          eapply mstepsF_trans; [exact Hms5 | exact Hms6]|].
  split; [exact T10|]. split; [exact T2|].
  split; [unfold RB_CLOB6A; rb_reg_frame|].
  split; [exact RDB6|]. split; [exact K0|]. split; [exact K8|]. split; [exact K16|]. split; [exact K96|].
  split; [exact AG6|]. split; [exact GR6 | exact MI6].
Qed.

(** the contract's post, both cases, inside the Section *)
Lemma rbw_all : exists (regs' : bvmap 5 word) (m1 : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF) m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs' ra m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw usp
  /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_CLOB6A = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs' r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
  /\ (L = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out usp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A) m0 m1)
  /\ (0 < L ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw buf) (length bs) = Some bs
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 strm 8 (next_in + L) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (strm + 8) 4 (avail - L)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (strm + 16) 8 ((total + L) mod 2 ^ 64)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (strm + 96) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_adler6a wrap adler buf bs)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ((buf, L) :: (strm, 12) :: (strm + 16, 8) :: (strm + 96, 8) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out usp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A) m0 m1)
  /\ (forall x, m0 x <> None -> m1 x <> None)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 usp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A.
Proof using ADLER AW AZ BAD BAV BNI BSZ BTO BWR CAD CAV CKT CNI CRC CST CTO CWR H47 HCAN HHI HLB HPOS HS1 HS63 HS8 HSTZ HT1 HT63 HT8 HWW HZW IZ1 IZ2 MEMCPY MI0 MSTK MZ P1 P10 P11 P12 P2 RCK RET RI RK RPOS RTC RW RWs RZ RZs SHB0 SSTK SW0 SZ0.   (*            pinned (           ), the Section names this proof uses *)
  pose proof rb_len_bd as (LB & _ & _).
  destruct (Z.eq_dec L 0) as [L0|LN].
  - destruct (rbw_zero L0) as (R & M & Hms & E10 & E2 & Hfr & AG & GR & MI & SK).
    exists R, M. split; [exact Hms|]. split; [exact E10|]. split; [exact E2|]. split; [exact Hfr|].
    split; [intros _; exact AG|]. split; [intros LP; exfalso; clear - LP L0; lia|].
    split; [exact GR|]. split; [exact MI | exact SK].
  - assert (LP : 0 < L) by (clear - LB LN; lia).
    destruct (rbw_pos LP) as (R & M & Hms & E10 & E2 & Hfr & RDB & K0 & K8 & K16 & K96 & AG & GR & MI).
    destruct (rb_facts LP M AG) as (SK & _).
    exists R, M. split; [exact Hms|]. split; [exact E10|]. split; [exact E2|]. split; [exact Hfr|].
    split; [intros L0; exfalso; clear - LP L0; lia|].
    split.
    { intros _. split; [exact RDB|]. split; [exact K0|]. split; [exact K8|]. split; [exact K16|]. split; [exact K96|].
      eapply agree_out_weaken; [exact AG|]. intros x Hx. clear - Hx.
      unfold RB_FALL, stk_out in *. cbn [in_franges] in *. lia. }
    split; [exact GR|]. split; [exact MI | exact SK].
Qed.

End RBW.

(** read_buf's contract on the both image (Both/D6A/ReadBufB6a.read_buf_run6aF, r5), from the footprint contracts of
    the three functions it calls *)
Theorem read_buf_run6aF_ok :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memcpy_run6aFk ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.adler32_run6aF ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.crc32_run6aF ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.read_buf_run6aF.
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros MEMCPY ADLER CRC. unfold read_buf_run6aF.
  intros RNG m0 regs strm buf size next_in avail total adler state wrap bs usp ra.
  intros. eapply (rbw_all RNG m0 regs strm buf size next_in avail total adler state wrap bs usp ra); eassumption.
Qed.

End FXG.
