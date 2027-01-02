(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_9.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_9.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: none. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                         4 border Require(s) re-pointed at the twin's D17b/ texts, 14 line(s) changed; nothing else differs *)
(* seat G (           , subagent of           ), the both image: build_tree, part 9, the main loop composed (both-patched.dis l.131891-      : f + 0x708 .. f + 0xb64): one iteration (tripA) and the loop (e_loopA) against the model's build_tree_loop4, WRITTEN with the ASan text's model lemmas (pq_flatA, RNGA, RNGA_set, tripS, tripS_flat, L4_stepA: word for word) and the both blocks of parts 5, 6, 7. What the both code changes: both pqdownheap(s, tree, 1) of an iteration are CALLS, discharged in part 5 (rm_runB: pqremove) and part 7 (s_runB: the second one, with the loop's tail), so an iteration is five lemmas in a row and no unfolding of the model's pqdownheap is needed; the ASan e_removeA, s_xA and the citations of part 8 (the inlined copies' inner loops) have no counterpart here. The loop's lemmas carry the callee's contract (Section hypothesis HPQD), the call's sp (SPq), the shadow base's cells (shbase_ok) and the frame cells the loop reads (LOC, LOC2, LOCM on the loop's entry memory); the loop leaves &heap_max in x10 for the block behind it (part 10's g1A). No run of the symbolic executor is in this text. The other comments are the ASan text's. *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 9: the main loop's last block (+0xd90:
   heap[k] = node, node++, the test), then the loop's compositions: pqremove (parts 5 and 8 against U's pqdownheap),
   the node (part 6), the second pqdownheap (parts 7 and 8), one iteration, and the loop against U's
   build_tree_loop4 (D6U/BuildTree6u_5's e_trip / e_loop shape). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require PqDownHeapB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_pq.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_BtA_9 () := KReplay.lz_vm "##g6I47Corelib4Init9Datatypes3nat00C!sE15Logic8eq_ind_rI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tq<4bool00C56Stdlib6ZArith6BinInt1Z3lebK!sc+7Numbers7BinNums1Z02!sD=8positive!sKI3C!v%x;ds_heap_len!t0\4D17b3D6U=BuildTree6u_59l1_bt_s13!t$|2!t$|0!t$s8!t$&9!t#{8!t#{5!t#{4!t#{3!t#{2!t#{1!~=l>!t-+Model6bt_upd!t,l5T!s<$heap_get!#4Dx8SMALLEST!u,r@build_tree_loop4!#8$<addI!#:962eq!#8_>subC@!y9_4DUAU3Tr23D6A5BtA_93FXG4Walk2Ml4Trip5tripS!v:l6ZIface7arr_setI!#:o>0!wXr:pqdownheap!yay<set!#;$d!vQ?!{l|7!#=2%!t+y!#>8'max!~|xs!v6{!xA,!u1o!xA&6wrap16!u0y4Freq!u$s5wrap8!x1r9depth!{B`!#;894dmaxK!#H@;list01I4!#6_%9micromega:ZM!s1';!#6t$!t[$!#I4>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_soundK!#=v:!t\>bool!t\8!t:-=!t:0C!yw<4fi!tS/!#<\51!#R|76!#R|$!~Pl!#D`1;b!#;wu!t22C!#>5+!t:~!t:%!uF+!#:/n!t22<bt_!#60d!#>L@set_L!vE}:bt_!t1s!#9B/!wE~!wE,!t3~7bt_!#=Vo!#La0se!t,r!{m6!t2~!t2+!#Bws!t22?!u>&!t6~!t6$!uB+getC?!#A:^!#O9A8pq_flatA!vP~!vP,lenK!#eh?!#X1s=l1_bt4_unfold".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation U := (bt_upd ds t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.
(* seat G, the both image: the callee's contract (          's        of          ); the assembly discharges it
   with Both/D6A/PqDownHeapB6aW's theorem *)
Hypothesis HPQD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.PqDownHeapB6a.pqdownheap_run6aB.

Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

(* seat G, the both image: the sp at the calls of pqdownheap: sa on the fake-frame path, sa - 96 on the real-stack
   path (the contract's premise) *)
Variable (SPq : Z).
Hypothesis HSPq : sa - 96 <= SPq <= sa.

Local Abbreviation GB := (BtA_1.GB S sa).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation LOC2 := (BtA_2.LOC2 S sa t).
Local Abbreviation LOCM := (BtA_5.LOCM S sa).
Local Abbreviation MREGS := (BtA_5.MREGS S sa t SPq).
Local Abbreviation tsize_elems := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.elems_range t).

(* the registers the main loop may change: its blocks' lists together (the removal and its call, the node's three
   stretches, the second call and the tail) *)
Definition CLOBE : list reg :=
  [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 22; 23; 25; 26; 28; 29; 30; 31]%bv.
(* one frame step: a block's frame list inside CLOBE *)
Local Ltac frc H r Hr := rewrite (H r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

(* ---------------- one iteration of the main loop, and the loop, against U's build_tree_loop4 ---------------- *)
Section Ml.
Variables (BC : arr) (OL SL MC : Z).
Local Abbreviation W6 FC DL HP HL HM DP := (U FC DL HP HL HM DP BC OL SL MC).

Lemma pq_flatA : forall FC DL HP HL HM DP k,
  pqdownheap (W6 FC DL HP HL HM DP) t k = W6 FC DL (ds_heap (pqdownheap (W6 FC DL HP HL HM DP) t k)) HL HM DP.
Proof using.
  intros. rewrite (pqdownheap_shape (W6 FC DL HP HL HM DP) t k) at 1. rewrite bt_set_heap. reflexivity.
Qed.

Definition RNGA (FC DP : arr) : Prop :=
  (forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256)
  /\ arr_len FC = tsize t /\ arr_len DP = 573.

Lemma RNGA_set : forall FC DP node a b, RNGA FC DP -> 0 <= node < tsize t ->
  RNGA (arr_set FC node (wrap16 a)) (arr_set DP node (wrap8 b)).
Proof using.
  intros FC DP node a b (RF & RD & LF & LD) Hn.
  split; [|split; [|split; [rewrite arr_len_set; exact LF | rewrite arr_len_set; exact LD]]].
  - intros i Hi. rewrite arr_get_set. destruct (_ =? i); destruct (arr_inb FC _); cbn [andb];
      [pose proof (wrap16_range' a); lia | apply RF; exact Hi..].
  - intros i Hi. rewrite arr_get_set. destruct (_ =? i); destruct (arr_inb DP _); cbn [andb];
      [rewrite wrap8_mod'; apply Z.mod_pos_bound; lia | apply RD; exact Hi..].
Qed.

(* one iteration: pqremove with its call (part 5), the node (part 6), the second pqdownheap with its call, node++
   and the test (part 7) *)
Lemma tripA : forall regs m1 m FC DL h hl HM DP node Fv FBa,
  CI m1 m (W6 FC DL h hl HM DP) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 ->
  LOC m1 Fv FBa -> LOC2 m1 -> LOCM m1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.PQ t hl h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 ->
  RNGA FC DP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  2 <= hl <= 572 -> 3 <= HM <= 573 -> 0 <= node < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  MREGS regs hl node ->
  let n := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h 1 in
  let HP2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap (W6 FC DL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h hl)) (hl - 1) HM DP) t 1) in
  let m_ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get HP2 1 in
  let FC' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set FC node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC n + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC m_)) in
  let DL' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DL m_ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 node)) n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 node) in
  let HP3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node in
  let DP' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DP node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.dmax DP n m_ + 1)) in
  let tr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap (W6 FC' DL' HP3 (hl - 1) (HM - 2) DP') t 1 in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x708)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 1 <? hl - 1 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x708)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0xb64)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W6 FC' DL' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap tr) (hl - 1) (HM - 2) DP')
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.PQ t (hl - 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap tr) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap tr) = 573
    /\ MREGS R (hl - 1) (node + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5304)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBE = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HH HPQD HSPq Htt mem ra.
  intros regs m1 m FC DL h hl HM DP node Fv FBa HC HZ HSB HL0 HL2 HLM HPQ HLh HRN LDL Hhl Hhm Hnode HR0. cbv zeta.
  pose proof HRN as (RFC & RDP & LFC & LDP).
  pose proof Htt as Htt'. pose proof tsize_elems as Hte. pose proof elems_range as He.
  assert (Rn : 0 <= arr_get h 1 < tsize t) by (apply HPQ; lia).
  (* pqremove: part 5, with its call *)
  destruct (BtA_5.rm_runB F mem0 mem S p PBL ds ra sp sa t RNG HH HPQD FC DL HM DP BC OL SL MC SPq HSPq
              RFC RDP LFC LDP regs m1 m h hl node Fv FBa HC HZ HSB HL0 HLM HPQ HLh Hhl ltac:(lia) HR0)
    as (R1 & m2 & Hms1 & HC1 & HP1 & HL1 & HR1 & Hfr1).
  set (HP2 := ds_heap (pqdownheap (W6 FC DL (arr_set h 1 (arr_get h hl)) (hl - 1) HM DP) t 1)) in *.
  assert (Rm : 0 <= arr_get HP2 1 < tsize t) by (apply HP1; lia).
  (* the node: part 6 *)
  destruct (BtA_6.n_1A F mem0 mem S p PBL ds ra sp sa t RNG HH SPq R1 m1 m2 FC DL HP2 (hl - 1) HM DP BC OL SL MC
              node (arr_get h 1) Fv FBa HC1 HZ HL0 HL2 HLM HL1 ltac:(lia) ltac:(lia) ltac:(lia) Hhm HR1)
    as (R2 & m3 & Hms2 & HC2 & HR2 & Hfr2).
  destruct (BtA_6.n_2A F mem0 mem S p PBL ds ra sp sa t RNG HH SPq R2 m1 m3 FC DL
              (arr_set HP2 (HM - 1) (arr_get h 1)) (hl - 1) (HM - 1) DP BC OL SL MC node (arr_get h 1) (arr_get HP2 1)
              Fv FBa HC2 HZ HL0 HLM ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HR2)
    as (R3 & m4 & Hms3 & HC3 & HR3 & Hfr3).
  replace (HM - 1 - 1) with (HM - 2) in HC3 by lia.
  destruct (BtA_6.n_3A F mem0 mem S p PBL ds ra sp sa t RNG HH SPq R3 m1 m4 FC DL
              (arr_set (arr_set HP2 (HM - 1) (arr_get h 1)) (HM - 2) (arr_get HP2 1)) (hl - 1) (HM - 2) DP BC OL SL MC
              node (arr_get h 1) (arr_get HP2 1) Fv FBa HC3 HZ HL0 HLM RFC RDP LFC LDP LDL Hnode Rn Rm HR3)
    as (R4 & m5 & Hms4 & HC4 & (A10 & A11 & A12 & A1) & Hfr4).
  set (FC' := arr_set FC node (wrap16 (arr_get FC (arr_get h 1) + arr_get FC (arr_get HP2 1)))) in *.
  set (DL' := arr_set (arr_set DL (arr_get HP2 1) (wrap16 node)) (arr_get h 1) (wrap16 node)) in *.
  set (HP3 := arr_set (arr_set (arr_set HP2 (HM - 1) (arr_get h 1)) (HM - 2) (arr_get HP2 1)) 1 node) in *.
  set (DP' := arr_set DP node (wrap8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.dmax DP (arr_get h 1) (arr_get HP2 1) + 1))) in *.
  pose proof (RNGA_set FC DP node (arr_get FC (arr_get h 1) + arr_get FC (arr_get HP2 1))
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.dmax DP (arr_get h 1) (arr_get HP2 1) + 1) HRN Hnode) as HRN'.
  fold FC' DP' in HRN'. destruct HRN' as (RFC' & RDP' & LFC' & LDP').
  assert (HL3 : arr_len HP3 = 573) by (unfold HP3; rewrite !arr_len_set; exact HL1).
  assert (HPQ3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.PQ t (hl - 1) HP3).
  { unfold HP3. intros i Hi. rewrite !arr_get_set.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; try lia; apply HP1; lia. }
  (* the registers behind the node: part 7's SXREGS, from part 6's N2REGS through n_3A's frame *)
  destruct HR3 as (((P23 & P22 & P26 & P19 & P25 & P18 & P24 & P27 & P20 & P21 & P9 & P2) & P13 & P17 & P5)
                   & Q12 & Q10 & Q14).
  assert (HX4 : BtA_7.SXREGS S sa t SPq R4 node).
  { unfold BtA_7.SXREGS.
    repeat split;
      lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr4 r eq_refl); assumption end. }
  (* the second pqdownheap with its call, and the tail: part 7 *)
  destruct (BtA_7.s_runB F mem0 mem S p PBL ds ra sp sa t RNG HH HPQD FC' DL' (HM - 2) DP' BC OL SL MC SPq HSPq
              RFC' RDP' LFC' LDP' R4 m1 m5 HP3 (hl - 1) node Fv FBa HC4 HZ HSB HL0 HL2 HPQ3 HL3
              ltac:(lia) ltac:(lia) A10 A11 A12 A1 HX4)
    as (R5 & m6 & Hms5 & HC5 & HP5 & HL5 & HR5 & H10 & Hfr5).
  exists R5, m6. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
  split; [exact HC5|]. split; [exact HP5|]. split; [exact HL5|]. split; [exact HR5|]. split; [exact H10|].
  intros r Hr. frc Hfr5 r Hr. frc Hfr4 r Hr. frc Hfr3 r Hr. frc Hfr2 r Hr. exact (Hfr1 r ltac:(eapply reg_in_sub; [|exact Hr]; reflexivity)).
Qed.

Section Trip.
Variables (FC DL HP : arr) (HL HM : Z) (DP : arr) (node : Z).
Let n := arr_get HP 1.
Let HP1 := arr_set HP 1 (arr_get HP HL).
Let HP2 := ds_heap (pqdownheap (W6 FC DL HP1 (HL - 1) HM DP) t 1).
Let m_ := arr_get HP2 1.
Let FC' := arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)).
Let DL' := arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node).
Let HP3 := arr_set (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node.
Let DP' := arr_set DP node (wrap8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.dmax DP n m_ + 1)).
Definition tripS : deflate_state := pqdownheap (W6 FC' DL' HP3 (HL - 1) (HM - 2) DP') t 1.

Lemma tripS_flat : tripS = W6 FC' DL' (ds_heap tripS) (HL - 1) (HM - 2) DP'.
Proof using. unfold tripS. apply pq_flatA. Qed.

Lemma L4_stepA : forall f,
  build_tree_loop4 (Datatypes.S f) (W6 FC DL HP HL HM DP) t node =
    if 2 <=? HL - 1 then build_tree_loop4 f tripS t (node + 1) else tripS.
Proof using.
  (*            speed (proof only), CARRIED from the placed ASan twin                          (md5                                 ,
     speed by            ): stage by stage with       's let-free unfolding lemma BuildTree6u_5.l1_bt4_unfold and its
     stage Definitions l1_bt_s*, instead of autorewriting the zeta-expanded goal of cbn [build_tree_loop4] *)
  ltac2:(KReplay.run1z (kr_t_BtA_9 ()) [] "#$j0p%1p%2p%3p'2g0000g000OS1!s-$mS11g002SS12Q!s1$33S13g003PS14g003ng004SS15O1O1S16g0058S17g006ZS18g0084S19g009NS1:Q1:g00:hS1;g00<AS1<g00=ZS1=g00?3S1>Q1=Q1>g00@Lg00Aeg00C>g00DWS1?p,2dsp,1tp,2FCp,2DLp,2HPp,2H!s0$Mp,2DPp,2BCp,2OLp,2SLp,2MCO<S1@O1O1p,1tO2S1AO1g00F6S1BQ1@g00GNS1CO2S1DO2O1Q1BQ1AQ!s8%EO2!tD%4nodeQ1DQ1EO5!s514p,1tQ1E!s<&!s6'D!s6-!s/%2!tP'FO1O2g00HmS1Gf0Q1Fp,1tg00JMS1H!t++4Q!v~$2S1IO4Q1Fn010!s#$20101S1J!wc%JjS1KQ11f0Q!wv$Q13Q!wX$KDS1!v;$L!sr/MO2S1NQ1Gf1g00KaS1O!u#%!t3$O!t3-000S1PO3i201dpB0120Q10!t0$!wW7g00MIS1Qg00NaS1R!wg$!tH'!vt$@Q17Q1@O1S1SO2S1TO4S1U!x2JV!tG$K!s+$!u],!sx$8Q19Q!y{$Q1;Q1<!ya%!yg+O?S1Wg00PYS1Xf0Q1LQ17f0O1!v5,!wb%!s6+3S1Y!u&,!vZ,Z!y7+Y!s=/[!y<2ZQ1[!y<-!s5$!y+&[!y<2Z!y<=\O1O2!wn$Q1\!wi-\!xv1Q1PO3!wdEQ1U!uo%Q1V!up/S1]!wBC!w?YQ1Wf0!vt3^O1Q!vd-^!tV/_!vd5_!vd1_!vT'_!vdM`!vd-`!vd-`!vdARg00R<S1aQ!{/+SO3S1bQ1R!v'Y!w];QQ!|92f0O4S1c!wt'!s\9c!|DH!xW/!sRC!wq3d!wq1d!wq/e!wq5e!wq1!wa+e!wqMf!wq-f!wq-f!wq6i211z!wv$1!wv%Q!wq/!u<,g!wv~!wv&Q1bO4S1h!wwAh!ww~!ww%i!yQ$!wv'i!wv/j!wv0f0Q1j!wu+!s4%!wd&j!wt0f0!ws=k!ws-k!ws-k!|f;!wn&!#:-%!w[~!w[&!x}+f0O3O4S1l!wgAl!wg~!wg%mO1Q1g!wh+m!wh/n!|`2gQ1n!|`-!s5$!wj&n!|`2g!wk=o!wk-o!wk-o!wk~!wkY!t@$!wn%pQ1Lf0!v;/q!w0Sr!w01r!ss/s!w05s!w01s!vx's!w0Mt!w0-t!w0-t!w0A!#B%<STS1u!vk>pQ1M!v5SvO1!s\FS1w!#>0X!#B1$!w='!x11x!w<5x!w<1x!w+'x!w<My!w<-y!w<-y!#AYWp,3HP2Q1MQ1Lg00U2S1z!sPB!vjE{O1S1|!v%/}!sV@~!wBMg00VTS20g00WlS21Q20f0Q1z!wN'3S22Q1LQ1zQ22!#4g-O2S23!s=$3!|0&{!to-24O3!wr224!wr024!wb&24!wrL25!wr,25!wr,25!#BgA!#3'&!w8%!{3+26!#4NM20Q!v=$Q1~Q1zQ1~!v?+7!v?'7!v?38!s=$8O1f0!v-3f0!v,/f0!#;t5!v'B9!v'-9!v'-9!#7?EM!uoX!{WBq!zS?2:!v&$:!vT+;!vT';!vT3<!s=$<O1Q26!y]56!y]16!y]'6!vXM=!vX-=!vX-=!vXBQ!#Ri$M!{O/>!vhv2>!vh@?f0!vb&@!vb'@!vb3A!s=$A!vb}B!vb-B!vb-B!#:KW!#=o&!ux$2>Q1gO4S2C!v'FD!#9^M!wF$!#Tk%z!#Tk2S2E!vR$E!vR}F!vR-F!vR-F!#T<X!v>%!xp&DO1S2G!zX/Hp!#T=g!#8_-!v6zI!v6-I!v6-I!#7}B!}4S!vf@!#4m@J!w+$J!u{}K!u{-K!u{-K!#4CD!u~$!xg,L!v3m2L!v3@Mf0!v,{N!v,-N!v,-N!#3f]Q2CQ2L!t^$S2O!uVFP!|6M!#]>$!u{rQ!u{-Q!u{-Q!#37M!#MJ'FC!t-&g00YOS2RQ1Hg00ZfS2SQ2P!t[&O3S2TQ!s8,26O3S2UO2S2VO1O4!y4&!v\E!vYJ!#A$'!vC\W!vC-W!vC-W!vC-000!#DC;2FC!un&X!|GL!v}?Q!vx$f0Q2UO2!vQP!v$cY!v$-Y!v$-Y!#3IC!v$,!x^%Z!v$nQ2X!#\B$!v$~!v$3[!v$-[!v$-[!#3DM!uF>Q2Z!uG%S2\!uJ1!s[+DP!||,\AS2]Q1H!vj$RQ13g00]WS2^!t=0!sq3!#4H?_Q26O2S2`Q2^Q2_Q1gO2S2aO2Q2aQ2!#hg3!#8k+b!u,%c!t#;d!}nG!#k[%!wXOe!wX-e!wX-e!}\A!wX12\!v~,LQ26Q2R!t7'!uL$f!wN,!uX=g!uXD!#n2&!uE>h!uE-h!uE-h!uEWQ2f!{P$!uC1i!uCE!u@A!#P[+!u,+j!u,-j!u,-j!#6&JDP!#3$%k!#3$B!u^1!uD/!|14Q!|+1f0Q!{0&f0!{/0!#[T,!#3T%!#3A<!uj,l!uj-l!uj-l!#5lJDP!#8n%m!uj}Q2kf0O2f0Q2k!wR3!ujVn!uj-n!uj-n!#5VN!u9%!z`&O!tV'!{z+S2o!uSMQ2mO2Q2m!uUBS2p!}m;q!{S>!}g%O2S2r!uo-r!uo-r!{GD7Q2qO1S2s!xS8f0!s}'1WQ2q!t$%!#\7+!#f,,2!#f,3!sl%N!se+!w&;!#Ez'!#Ve'6O2S2uQ26O4!wE6v!wE$u!wE;g00_0!z}'!}l$!yaI!uP1w!uP-w!uP1!yQ'S2x!vc'MQ2x!#{?$`Eg00`eS2yO1g00aQQ!s0&b1Q1Rf!$-;$bOQ1R!s<%mg00cQS2z!s8'd<g00d[S2{Q2{g00e;S2|g00e[!t/%fFS2}!s1&i!tK$5O2S2~g00gLS3!t^%6O2O3g00goQ!sS$!s+'~Q!sG&!#;_'31O3Q31O3O4g00hVO7g00i6Q!t_&Q2|!u$$iXf0f2g00jJS32Q1!s1$dS33O2!yK$2g00kDf0f2O2Q33O3dg00l0!tv%lOf!t/$i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!w4$5!z]'R!#oI%6O!#ew$q!xL-3pB1125f0!y^$O1i267__arith!sy$6!sh&2uQ2L!v?$lm!s6&!{c3!zu$2!zuG!#Or$!zg5Q1Mf0Q!~7;!z-234!z-,34!|X>!ta:!{{+!t>K!#gm,35!{F9Q32!v/31Q!s_@2Q2Lf0O6i271H!w8$7!vt60Q!#3>,S36!#3A@0Q!}B?S37O3eQ2sg00mIS38!v74!#7S&!v7;O6Q17Q2tO1S39g00nm!#5>3O6!#7#539O2Q!u36S3:Q37O3S3;eQ3;e!sa&3:!uL2!$8I?3<O3e!#8D9!#7-+CO3S3!#fS'0Q3!#fS,3!#fS2!sy?8!sy&O2S3>!sv->!sv->!sv8!#Y>0!#><2!#:t;3?!|=33g010YS3@!ssR!sn3>!ws8!u[&0Q3?Q1!#LE&!#Z^$O2S3A!uj-A!uj-A!vbP19Q3?!#?y23B!t&-!#gW,3B!t&6S3CeQ3CeQ2ag012=S3D!#M>UQ1gO=O6Q2`Q!sfY26O=O6g013bS3EQ2g!u,%!#J5+g015@S3F!wr1!#KLC!si->O6Q3EQ2d!sd%!#Mg+Q!s|1!#Pt1!s~:!sf,>!u-$6cQ2!$:F&Q2b!ys$8<!v%V!sj-!yo?!#Up-!tG,!#TsY3G!yH-G!yH-G!}89Ug019aS3H!uV+!#cU-!x[JQ2TQ!sh[!z,%g01;A!#^|%!vU+V!yB$<`!t#X!sl-!wCK1<!tP2!#boh3I!wY-!#kp,3I!#5k:2!zm%6O3Q!#5%,!#h6N!sf&!up$zQ2MO1g01>DS3J!suXO<O6Q2GQ!se@>!seB1Q2DQ2HO2g01?hS3K!srXQ2H!z1%0Q2?!#uL%!vE:!#xjG!si&!vH'?O1!u\9!#y_IO6Q1|!shB!$:IC6Q24g01APS3L!so]!#?i'!vM$1Q1{Q1}O2Q!w?8!szL}!su$!|]J!$9U/{!$3k+24!|+%!|h/!$-hd3M!|w-M!|w-M!#<xR!u:<!#p58!$8=<!vu$1!$8@S!$8=H3N!$;t/3N!#NX-O!w$43O!w$03O!vp&3O!w$MP!w$-P!w$-P!w$lw!uJ01w!uJ/Q!uJ5Q!uJ1Q!uJ'Q!uJMR!uJ-R!uJ-R!uJ9vg01C4!xm/!$=h0!u#+7!#J;$!yJ:pp!$F4I!#K\,!sfV6Q1S!si9p!$_mKO6Q1ZQ!#499!skI!#4:/1T!sscS!sn%XQ1VQ1]O2g01DZ!vE8!$];FQ1]!#9I&!$[|+Q1T!#9N<!ukQQ1T!#?jN!$Hb2X!tg'C!tb$S3S!$L~%3SO!$^H5CO3S3TO1Q!$dD+3T!$dD$3U!|O2DQ3U!|O-!s5$!|O&U!|O2!$dD<3V!|O-V!|O-V!~s?J!s5'Gg01FB!$2w$@!tl-O4g01Faf0!s=3O6i281fpB0128o").
Qed.
End Trip.

(* the main loop, f + 0x708 .. f + 0xb64 *)
Lemma e_loopA : forall f regs m1 m FC DL HP HL HM DP node Fv FBa,
  CI m1 m (W6 FC DL HP HL HM DP) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 ->
  LOC m1 Fv FBa -> LOC2 m1 -> LOCM m1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.PQ t HL HP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len HP = 573 ->
  RNGA FC DP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  MREGS regs HL node ->
  2 <= HL -> 2 * HL - 1 <= HM <= 573 -> 0 <= node -> node + HL <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  HL - 1 <= Z.of_nat f ->
  exists R m' FC' DL' HP' HM' DP',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.build_tree_loop4 f (W6 FC DL HP HL HM DP) t node = W6 FC' DL' HP' 1 HM' DP'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x708)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0xb64)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W6 FC' DL' HP' 1 HM' DP') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.PQ t 1 HP' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len HP' = 573
    /\ RNGA FC' DP' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DL' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t
    /\ MREGS R 1 (node + HL - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5304) /\ HM' = HM - 2 * (HL - 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBE = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HH HPQD HSPq Htt mem ra.
  induction f as [|f IH];
    intros regs m1 m FC DL HP HL HM DP node Fv FBa HC HZ HSB HL0 HL2 HLM HPQ HLh HRN LDL HRE Hhl Hhm Hn0 Hnh Hf; [lia|].
  pose proof Htt as Htt'. pose proof tsize_elems as Hte. pose proof elems_range as He.
  assert (Hhl572 : HL <= 572) by lia.
  rewrite L4_stepA.
  destruct (tripA regs m1 m FC DL HP HL HM DP node Fv FBa HC HZ HSB HL0 HL2 HLM HPQ HLh HRN LDL
              ltac:(lia) ltac:(lia) ltac:(lia) HRE)
    as (R1 & m2 & Hms1 & HC1 & HP1 & HL1 & HR1 & H10 & Hfr1).
  pose proof (RNGA_set FC DP node
                (arr_get FC (arr_get HP 1)
                 + arr_get FC (arr_get (ds_heap (pqdownheap (W6 FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP) t 1)) 1))
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.dmax DP (arr_get HP 1)
                   (arr_get (ds_heap (pqdownheap (W6 FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP) t 1)) 1) + 1)
                HRN ltac:(lia)) as HRN1.
  assert (LDL1 : arr_len (arr_set (arr_set DL
             (arr_get (ds_heap (pqdownheap (W6 FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP) t 1)) 1)
             (wrap16 node)) (arr_get HP 1) (wrap16 node)) = tsize t) by (rewrite !arr_len_set; exact LDL).
  destruct (Z.leb_spec 2 (HL - 1)) as [C|C].
  - replace (1 <? HL - 1) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
    rewrite (tripS_flat FC DL HP HL HM DP node).
    destruct (IH R1 m1 m2 _ _ _ (HL - 1) (HM - 2) _ (node + 1) Fv FBa HC1 HZ HSB HL0 HL2 HLM HP1 HL1 HRN1 LDL1 HR1 C
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m3 & FC' & DL' & HP' & HM' & DP' & E2 & Hms2 & HC2 & HP2 & HLh2 & HRN2 & LDL2 & HR2 & H102 & EHM & Hfr2).
    exists R2, m3, FC', DL', HP', HM', DP'. split; [exact E2|].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HP2|]. split; [exact HLh2|]. split; [exact HRN2|]. split; [exact LDL2|].
    split; [replace (node + HL - 1) with (node + 1 + (HL - 1) - 1) by lia; exact HR2|].
    split; [exact H102|].
    split; [lia|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - replace (1 <? HL - 1) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
    assert (EHL : HL = 2) by lia.
    rewrite (tripS_flat FC DL HP HL HM DP node). unfold tripS. replace (HL - 1) with 1 in * by lia.
    eexists R1, m2, _, _, _, (HM - 2), _. split; [reflexivity|].
    split; [exact Hms1|]. split; [exact HC1|]. split; [exact HP1|]. split; [exact HL1|].
    split; [exact HRN1|]. split; [exact LDL1|].
    split; [replace (node + HL - 1) with (node + 1) by lia; exact HR1|].
    split; [exact H10|].
    split; [lia | exact Hfr1].
Qed.

End Ml.

End Walk.
End FXG.
