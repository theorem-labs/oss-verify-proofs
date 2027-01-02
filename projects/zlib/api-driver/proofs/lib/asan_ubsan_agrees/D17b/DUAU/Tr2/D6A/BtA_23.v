(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_23.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_23.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: none. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                          3 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* seat G (           , subagent of           ), the both layer: the NON-WALK part of D6A/BtA_23.v after the split by name (          's       , printed clock          ;             's split rule, board       ): the five utility lemmas that name nothing of the family's walk texts and no number of the image (rwin_grow, exec_grows, grows_of, ag_step, disj_weaken), names and statements unchanged, in the template's sections (the section variables they do not use change nothing in their closed statements). The walk composition and everything that stands on BtA_1 .. BtA_22 is in Both/D6A/BtA_23W.v. Made by                          from the ASan text and by                         (the Require lines of bound texts take `.Both.`; nothing else changes). The comments below are the ASan text's. *)
(* reloc14 f76da5b6afefba7338dbba11b32c44b0 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 23: the walk from the frame's header
   (+0xac, either frame) to the epilogue (+0x1928) as one lemma against the model's build_tree: U's
   BuildTree6u_11.build_tree_run with the ASan blocks (BtA_1 .. BtA_22), __asan_memset as a Section hypothesis. The
   walk's writes are summarized as WW (the state, the spills, the frame and its shadow, memset's window). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F GenCodesModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_6.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (RNG : footprint).

(* the state's window across a run: its shadow stays writable *)
Lemma rwin_grow : forall m m' n, DeflKitA6a.rwin m S n -> mem_grows m m' -> DeflKitA6a.rwin m' S n.
Proof using.
  intros m m' n (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5) G.
  split; [exact Ha|]. exists RLO, RHI. repeat (split; [assumption|]).
  unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact H5|].
  apply ShadowKitA.wmono_grow. exact G.
Qed.

Lemma exec_grows : forall ms ms', Exec.msteps s6a_segs ms ms' -> mem_grows (ms_mem ms) (ms_mem ms').
Proof using.
  intros ms ms' H. induction H as [ms|ms ms1 ms2 [_ Hs] _ IH]; [apply mem_grows_refl|].
  eapply mem_grows_trans; [exact (MstepsGrows.step_mem_grows s6a_segs _ _ Hs) | exact IH].
Qed.

Lemma grows_of : forall R1 R2 pc1 pc2 m1 m2,
  mstepsF s6a_segs RNG (mkst R1 pc1 m1 s6a_rom) (mkst R2 pc2 m2 s6a_rom) -> mem_grows m1 m2.
Proof using.
  intros R1 R2 pc1 pc2 m1 m2 H. exact (exec_grows _ _ (mstepsF_msteps s6a_segs RNG _ _ H)).
Qed.

Lemma ag_step : forall (W G : franges) m1 m2 m3, agree_out W m1 m2 -> agree_out G m2 m3 ->
  (forall x, in_franges G x -> in_franges W x) -> agree_out W m1 m3.
Proof using.
  intros W G m1 m2 m3 H1 H2 HG. eapply agree_out_trans; [exact H1|]. eapply agree_out_weaken; [exact H2 | exact HG].
Qed.

Lemma disj_weaken : forall (W G : franges) a n, disj_franges W a n ->
  (forall x, in_franges G x -> in_franges W x) -> disj_franges G a n.
Proof using. intros W G a n H HG x Hx Hin. exact (H x Hx (HG x Hin)). Qed.

End Walk.
End FXG.
