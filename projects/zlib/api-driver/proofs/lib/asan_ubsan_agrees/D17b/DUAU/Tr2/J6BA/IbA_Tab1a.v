(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                            (2 patches). the TABLE arm's header RE-WALKED on the both image (B:L122810 .. L122846): the arm + 0x43c spills a2 to frame 112 and s11 to frame 176; the loop head + 0x450; in()'s return + 0x468; the counts + 0x56c; hold x25, bits x21, have x24, the loop's copy of bits x18, the address of next x17, t3 = 2; the byte fetch has the UBSan check x + 1 >= 2 (NEW premise 0 < x); in() is called through frames 456 / 448 and its return legs reload a7 from frame 472 and set t3; the refusal stub is IbIn6aW.pcb_innull. Every statement is RE-STATED. The header's offsets and register names are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 inflateBack's TABLE arm, the header,
   on the dsl ASan image (                          ; offsets from AddrAU.f_inflateBack). The arm +0x430 stores s9 to the
   arm temp FA + 344, then bits >= 14 goes to the counts (+0x548: s6 = left, s9 = in_desc, s11 = S + 156; the counts
   +0x554); else NEEDBITS(14)'s loop head +0x44c (a0 = bits, its copy s3 at the head). A trip takes the byte at next
   (+0x470; its shadow byte checked: the fast path when k = 0, the slow path's `blt` back to the load when k <> 0),
   next++ in `next`'s slot (s7), have--, hold += byte << bits, bits += 8; back to the head (old bits <= 5) or on to the
   counts. have = 0 calls in(in_desc, &next) (+0x454 .. jalr at +0x460; its return +0x464): 0 to the refusal stub
   (+0x2758), n to the byte.
   zlib 1.4 (unit-d           , read off                                 ): the arm + 0x410 spills s4 to FA + 240 and
   put (a2) to FA + 296; bits > 13 jumps to the counts + 0x518; else `mv a0,s2; li s8,6` and the loop head + 0x428
   (`mv s3,a0`); have = 0: in_desc from frame 432, in() is `jalr s10` (return + 0x43c), its refusal jumps to the stub
   + 0x2720; the byte + 0x448 (next's slot s7, the shadow byte off s9, the slow path + 0x484 back to the load at
   + 0x464); the loop test is `bltu s3,s8` (s8 = 6) at + 0x47c. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbIn6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbIn6aW.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].

(* the code points: NEEDBITS(14)'s head, in()'s return, the counts (BOTH: B:L122815, L122821, L122886) *)
Definition tab_H : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x450)).
Definition tab_R : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x468)).
Definition tab_E : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x56c)).
Definition itH_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [tab_H] [].
Definition itE_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [tab_E] [].
Definition itI_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in] [].
(* BOTH (b3): the refusal stub is the plain one, + 0x2900 (IbIn6aW.pcb_innull) *)
Definition itN_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull] [].

(** BOTH (b3): the arm's two spills: a2 (the value P) to FA + 112 first, then s11 (the value S4) to FA + 176 *)
Definition tab_spill (M : word -> option byte) (FA S4 P : Z) : word -> option byte :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 112)) (Z_to_le_bytes 8 P)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 176)) (Z_to_le_bytes 8 S4).

(** bits >= 14 at the arm: the two spills, a0 = 13, straight to the counts. P (a2's value) needs no bound: the
    spill stores its 64-bit value, whose bytes are P's (SymEx2.Z_to_le_bytes_mod64) *)
Lemma tab_skip : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S4 P bits : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
  0 < FA < 2 ^ 59 -> FA mod 32 = 0 -> 0 <= S4 < 2 ^ 64 -> 14 <= bits < 64 ->
  (forall x : word, FA + 112 <= bv_unsigned x < FA + 120 -> M x <> None) ->
  (forall x : word, FA + 176 <= bv_unsigned x < FA + 184 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_E) (tab_spill M FA S4 P) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA S4 P bits H9 H27 H12 H21 HFA HFAa HS4 Hb WF1 WF2 FpF.
  rewrite <- (zw_mod P) in H12. pose proof (Z.mod_pos_bound P (2 ^ 64) ltac:(lia)) as HP.
  unfold pcb_arm, tab_E, tab_spill. rewrite <- (Z_to_le_bytes_mod64 8 P) by lia.
  cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symexF s6a_segs itE_C 10%nat [true] (@nil (option expr))
    [(9, EVar 32%nat); (27, EVar 33%nat); (12, EVar 34%nat); (21, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 64)]
    NoRegions [FA; S4; P mod 2 ^ 64; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x43c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKIP" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SKIP" T end; fail]|].
  fr_done Hfr.
Qed.

(** bits <= 13: the same spills, a0 = bits, to the loop head (BOTH: no register holds the loop's bound 6) *)
Lemma tab_head : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S4 P bits : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
  0 < FA < 2 ^ 59 -> FA mod 32 = 0 -> 0 <= S4 < 2 ^ 64 -> 0 <= bits <= 13 ->
  (forall x : word, FA + 112 <= bv_unsigned x < FA + 120 -> M x <> None) ->
  (forall x : word, FA + 176 <= bv_unsigned x < FA + 184 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_H) (tab_spill M FA S4 P) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA S4 P bits H9 H27 H12 H21 HFA HFAa HS4 Hb WF1 WF2 FpF.
  rewrite <- (zw_mod P) in H12. pose proof (Z.mod_pos_bound P (2 ^ 64) ltac:(lia)) as HP.
  unfold pcb_arm, tab_H, tab_spill. rewrite <- (Z_to_le_bytes_mod64 8 P) by lia.
  cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symexF s6a_segs itH_C 10%nat [false] (@nil (option expr))
    [(9, EVar 32%nat); (27, EVar 33%nat); (12, EVar 34%nat); (21, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 14)]
    NoRegions [FA; S4; P mod 2 ^ 64; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x43c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HEAD" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HEAD" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** the trip's byte: next x lies in a range [P, P + L) with shz shadow (an input buffer); next's slot NF + 32 and that
    range are LayoutA ranges. From the head (have <> 0, a0 = bits). BOTH: the UBSan check x + 1 >= 2 against t3 comes
    first (the NEW premise 0 < x) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (NF x hold bits b P L : Z).
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32).
  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  (* BOTH (b3): t3 = 2, the bound of the UBSan check (the ASan section held s8 = 6, the loop's bound) *)
  Hypothesis H8s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 13.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis Hx0 : 0 < x.
  Hypothesis AmP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L.
  Hypothesis AmN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis Zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M P L.
  Hypothesis Cnx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (NF + 32) 8 x.
  Hypothesis Cb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M x 1 b.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (NF + 32) 8.
  Hypothesis FpP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L.
  Hypothesis FpPs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range x ltac:(lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 13 ltac:(lia) ltac:(lia)) as P13.

  Lemma tab_step_h : forall have, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> 0 < have < 2 ^ 31 -> bits <= 5 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_H) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + b * 2 ^ bits) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof.
    intros have H10 H21 Hhv Hb5. pre. unfold tab_H.
    pose proof (Z.pow_le_mono_r 2 bits 5 ltac:(lia) ltac:(lia)) as P5.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs itH_C 30%nat [true; true; false; true] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(17, EVar 32%nat); (23, ELit 2147450880); (28, ELit 2); (25, EVar 33%nat); (21, EVar 34%nat);
         (10, EVar 34%nat); (24, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^5); (34%nat, 6); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
        NoRegions [NF + 32; hold; bits; have; x; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x450))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-STEPH0" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G25-STEPH0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs itH_C 30%nat [true; true; true; true; true] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(17, EVar 32%nat); (23, ELit 2147450880); (28, ELit 2); (25, EVar 33%nat); (21, EVar 34%nat);
         (10, EVar 34%nat); (24, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^5); (34%nat, 6); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
        NoRegions [NF + 32; hold; bits; have; x; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x450))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-STEPH1" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G25-STEPH1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.

  Lemma tab_step_e : forall have, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> 0 < have < 2 ^ 31 -> 6 <= bits ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_E) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + b * 2 ^ bits) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 21; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof.
    intros have H10 H21 Hhv Hb6. pre. unfold tab_H, tab_E.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs itE_C 30%nat [true; true; false; false] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(17, EVar 32%nat); (23, ELit 2147450880); (28, ELit 2); (25, EVar 33%nat); (21, EVar 34%nat);
         (10, EVar 34%nat); (24, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
        NoRegions [NF + 32; hold; bits; have; x; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x450))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-STEPE0" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G25-STEPE0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs itE_C 30%nat [true; true; true; true; false] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(17, EVar 32%nat); (23, ELit 2147450880); (28, ELit 2); (25, EVar 33%nat); (21, EVar 34%nat);
         (10, EVar 34%nat); (24, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
        NoRegions [NF + 32; hold; bits; have; x; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x450))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-STEPE1" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G25-STEPE1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.

  (** from in()'s return with n bytes: have = n, the same byte (the loop's copy of bits is s2, which in() keeps).
      BOTH (b3): the leg sets t3 = 2 and reloads a7 from frame 472: x17 and x28 are CONCLUSIONS here, not
      hypotheses (in() clobbers both) *)
  Lemma tab_ret_h : forall FA n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n ->
    0 < FA < 2 ^ 59 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
    0 < n < 2 ^ 31 -> bits <= 5 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_H) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + b * 2 ^ bits) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 17; 21; 24; 25; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof.
    clear H23 H8s. intros FA n H9 H18s H10 HFA C472 FpF Hn Hb5. pre. unfold tab_R, tab_H.
    pose proof (Z.pow_le_mono_r 2 bits 5 ltac:(lia) ltac:(lia)) as P5.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs itH_C 30%nat [true; true; false; true] [RVal (EVar 32%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(9, EVar 38%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat);
         (10, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^5); (34%nat, 6); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 2^59)]
        NoRegions [NF + 32; hold; bits; n; x; b; FA] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x468))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RETH0" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G25-RETH0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs itH_C 30%nat [true; true; true; true; true] [RVal (EVar 32%nat); RVal (EVar 36%nat); RVal (EVar 39%nat); RVal (EVar 37%nat)]
        [(9, EVar 38%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat);
         (10, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^5); (34%nat, 6); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 2^59); (39%nat, 8)]
        NoRegions [NF + 32; hold; bits; n; x; b; FA; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x468))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RETH1" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G25-RETH1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Lemma tab_ret_e : forall FA n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n ->
    0 < FA < 2 ^ 59 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
    0 < n < 2 ^ 31 -> 6 <= bits ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_E) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + b * 2 ^ bits) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n - 1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 17; 21; 24; 25; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof.
    clear H23 H8s. intros FA n H9 H18s H10 HFA C472 FpF Hn Hb6. pre. unfold tab_R, tab_E.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs itE_C 30%nat [true; true; false; false] [RVal (EVar 32%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(9, EVar 38%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat);
         (10, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 2^59)]
        NoRegions [NF + 32; hold; bits; n; x; b; FA] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x468))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RETE0" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G25-RETE0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs itE_C 30%nat [true; true; true; true; false] [RVal (EVar 32%nat); RVal (EVar 36%nat); RVal (EVar 39%nat); RVal (EVar 37%nat)]
        [(9, EVar 38%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 34%nat); (18, EVar 34%nat);
         (10, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 2^59); (39%nat, 8)]
        NoRegions [NF + 32; hold; bits; n; x; b; FA; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x468))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RETE1" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G25-RETE1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End Trip.

(** have = 0 at the head: in(in_desc from frame 456, &next = a7) through frame 448 (BOTH: `jalr a2` at + 0x464,
    ra = + 0x468); s2 = bits *)
Lemma tab_call : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP bits : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 -> 0 <= bits <= 13 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 456) 8 CP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 448) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 18]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA NF CP bits H9 H17 H10 H24 HFA HNF HC Hb C456 C448 FpF. unfold tab_H, tab_R.
  symexF s6a_segs itI_C 20%nat [false] [RVal (EVar 34%nat); RVal (ELit AddrAU.f_ib_in)]
    [(9, EVar 32%nat); (17, EVar 33%nat); (10, EVar 35%nat); (24, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63); (35%nat, 14)]
    NoRegions [FA; NF + 32; CP; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x450))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CALL" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CALL" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** in() returned 0: have = 0, t3 = 2 and a7 reloaded from frame 472, to the refusal stub *)
Lemma tab_ret_fail : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> 0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw tab_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA NF H9 H10 HFA HNF C472 FpF. unfold tab_R, IbIn6aW.pcb_innull.
  symexF s6a_segs itN_C 10%nat [false] [RVal (EVar 33%nat)] [(9, EVar 32%nat); (10, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^48)]
    NoRegions [FA; NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x468))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETNULL" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RETNULL" T end; fail]|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
