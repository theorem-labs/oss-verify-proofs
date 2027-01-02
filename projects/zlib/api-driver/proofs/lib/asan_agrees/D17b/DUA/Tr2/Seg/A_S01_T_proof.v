(*                        (row A_S01_T,    ): THE r2 ASan D17b/DUA/Tr2/Seg/A_S01_T_proof.v, the proof
   frag_T_proofA of the fixed statement D17b/DUA/Tr2/Seg/A_S01_T.frag_T_stmtA (never edited), from           's
   relabel/e12 base of         D17b/DUA/Sp/A_fr_T.v (its 11-15 lemma names kept), composing the r2 walks A_tr_T0 .. T3
   (           ), ASpKitX.smallocA_spec,                               and                          ; Section
   hypotheses as the 11-15 proof's (R1): SMALLOC, GS_FRAME, ACI_DSLC. Numerals by meaning (                ).
             (           ): unary-literal facts hidden from lia and cell sizes by vm_compute (                      );
   premise dispatches one sentence per premise (                      ); the Qed split into the Section lemmas
   frT_extA, frT_midA, frT_postA, frT_repheadA, frT_sprivA, frT_presA, each stated over the context entries its proof text
   needs, generated from Show dumps (                        ,             ,               ,              ). *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin (kept beside as .source), PORTED TO THE ORIGINAL by                               (an ordered list of
   substitutions and block replacements with counts; the tool's text is the record of every change). A LABELLED
         of Orig/DUA/Sp/ASpFrags r0 (frag_T_stmtA; no statement of that text changes).
   WHAT DIFFERS FROM THE TWIN:
   - the four walks are the original's (A_tr_T0 .. T3): the real frame is 75 words [ws] at s1 = tr_s1 SPE (600
     bytes), then T0's last 104 bytes [fsv] and the bytes [top] above s1 + 704; s1 lies 704 or 720 below SPE; the
     walks hand the words on (ws, ws1, ws2) and T3 gives the contract's cells (ArmStmtA.aflo_cells) and four words;
   - __asan_stack_malloc_5 is asked 1568 bytes; V is the fake frame + 480; the arms' locals [+ 32, + 480) are cut out
     of the frame's junk as their own piece (cut6T) and go to ArmStmtA.afkA;
   - way (A): ac_sp F = s1 + 704, so BaseA's stack facts are stated at s1 + 704 (the zero shadow joins in three
     pieces: below    's frame,    's frame, target_run's own frame) and the three clauses over [ac_sp F, SPE) are
     over 0 or 16 bytes (two empty-range lemmas);
   - the frame predicate is ASpFrags.sprivXA, closed by ASpKitF.sprivXA_close from T3's cells, T0's [fsv] (kept by
     every later write) and the fake frame's cells;
   - slots_invA is over ArmStmtA.atrsA (A_tr_T3.t3_TA): the payload pointer and length come through the words 43 /
     44 of the three word lists, the seed through word 45. *)
(* reloc14 8c903e77cedaa312c46aee3e984b0ff4 *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r12): frag_T, target_run's prologue, from its
   entry to the repeat head (A_TR_REP): T0 (the frame and the saves), __asan_stack_malloc_5 (smallocA_spec), T1 (the fake
   frame's header and shadow), T2 (the seed, c0, the config shadow checks),                  (                       /
                    ), T3 (the armed flag and the run-constant slots). Section hypotheses the glue passes:
   - SMALLOC: mmap-port's FrameOccA.stack_malloc_occ6a at the heap (class 5);
   - GS_FRAME, ACI_DSLC: as frag_R's (A_fr_R).
          (H35, SpineStmtA r9): glob_shzS has 12 conjuncts (the stdout const's RELRO shadow left it). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeIF6a FrameA FrameOccA RtMemsetA DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_T1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_T2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_T3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_allocinjF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_allocinjXF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_S01_T.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_hclearA A_ksiteA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_S01_T_proof () := KReplay.lz_vm "##@TI47Corelib4Init9Datatypes4list00!sF25Logic2eq00C!s`;3app!sC,5Lists7ListDef6firstnK!sb<nat02!sEA1!t';5skipn!sD,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Transitive!sVE8symmetry!sQE<eq_S!sT%ic!u:??eq_proper_proxyC46Std!v'+4List<!w,%_!v/%35stdpp7tactics<f_equal_helpK!xN;1C!s@78!vV$d_r!sD23Nat3add!t[7;!tT$!tZ%!ye,7Numbers7BinNums1Z!z'5Peano2le!z'>6lengthC:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees6Common3Dsl8DslBytes4byte!sreState9sched_ext!{5<!|r%1!vS+9micromega;Zify!xi&7rew_iffC5!sM&6ZArith6BinInt1Z2leK!vv?2!sD=8po!{2%!sKI3!t6@!u?C5mkrel!#3x;!~;$0!u\<6of_nat!sF34Znat5Nat2Z6inj_leI!tT5:ZM!t_,!s]$!xF$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#7O<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!yi/!uO81!sF<6option02!uQF3!v|<8B!sJ&C!yM@CZ!sT$Checker_sou!wY?bool00K!sFA1!t@A=!t@0C!zI<4find!#3iA2!|D,N!|d+Nat1N6to_nat!~6>N02!#6\i6ltakeNC9!stT7DslSpec8KitFacts=!sq%_!#;-$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr.
Local Notation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation FKBo c F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).

(** a stack fact over a shorter range *)
Lemma stk_subT : forall m lo hi hi', stk psegs m lo hi -> lo <= hi' <= hi -> stk psegs m lo hi'.
Proof. intros m lo hi hi' (S0 & S1 & S2) H. split; [exact S0|]. split; [lia|]. intros a Ha. apply S2. lia. Qed.

(** a stack fact from a higher floor *)
Lemma stk_subloT : forall m lo lo' hi, stk psegs m lo hi -> lo <= lo' <= hi -> stk psegs m lo' hi.
Proof. intros m lo lo' hi (S0 & S1 & S2) H. split; [lia|]. split; [lia|]. intros a Ha. apply S2. lia. Qed.

(** bytes inside live blocks across a call that keeps them (FrameA.fk_keep) *)
Lemma bytes_at_fk_keepT : forall LB m m' A bs,
  bytes_at psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m m' ->
  (forall i, (i < length bs)%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_block LB (A + Z.of_nat i)) ->
  bytes_at psegs m' A bs.
Proof.
  intros LB m m' A bs (H0 & H1 & H) FK IN. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  assert (E : m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))).
  { apply FK; [lia| left; exact (IN i Hi)]. }
  rewrite E. reflexivity.
Qed.

(** U_fr_T's byte-list cuts, on the ASan image *)
Lemma bytes_at_skipnT : forall m A bs k, bytes_at psegs m A bs -> (k <= length bs)%nat ->
  bytes_at psegs m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H Hk. rewrite <- (firstn_skipn k bs) in H. apply (proj1 (bytes_at_app psegs m A _ _)) in H. destruct H as [_ H].
  rewrite length_firstn, Nat.min_l in H by exact Hk. exact H.
Qed.
Lemma bytes_at_firstnT : forall m A bs n, bytes_at psegs m A bs -> bytes_at psegs m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app psegs m A _ _)) in H. destruct H as [H _]. exact H.
Qed.

(** one byte as u8ro, from the overlay *)
Lemma u8ro_oneT : forall m a b, 0 <= a -> a + 1 <= 2^64 -> m (wa a) = Some b -> u8ro psegs m a [b].
Proof.
  intros m a b H0 H1 E. unfold u8ro, bytes_at. split; [exact H0|]. split; [cbn; lia|].
  intros i Hi. destruct i as [|i]; [| cbn in Hi; lia]. cbn [nth_error]. rewrite Z.add_0_r. unfold mrd. rewrite E. reflexivity.
Qed.

(* hide a fact from lia (a `clear - ..; unfold id in *` brings it back where it is needed) *)
Local Ltac hideT H := lazymatch type of H with ?T => change (id T) in H end.

(**      (           ): a cell list's byte size as a numeral by vm_compute, in a hypothesis / in the goal (cbn's
    unary arithmetic on CB 2016 / CB 4096 sizes cost 2-15 s per sentence) *)
Local Ltac szvm H :=
  repeat match type of H with context [Z.of_nat (cells_size ?c)] =>
    let v := eval vm_compute in (Z.of_nat (cells_size c)) in
    lazymatch v with Zpos _ => idtac | Z0 => idtac end;
    change (Z.of_nat (cells_size c)) with v in H end.
Local Ltac szvm_g :=
  repeat match goal with |- context [Z.of_nat (cells_size ?c)] =>
    let v := eval vm_compute in (Z.of_nat (cells_size c)) in
    lazymatch v with Zpos _ => idtac | Z0 => idtac end;
    change (Z.of_nat (cells_size c)) with v end.

(** r2 (           ): a window stated by symbol (ASpKitB.penvA_m_munchA: got_ssp, shad of image symbols) apart from a
    write window, by a disjointness lemma D: got_ssp unfolded, each shad of a numeral computed, then lia *)
Local Ltac dwa_win D :=
  apply D;
  try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp;
  repeat match goal with
  | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad ?x] =>
      let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x) in
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x) with v
  end;
  lia.

(** one write phase keeps every address outside its window; phases compose *)
Lemma eqon_munchT : forall W (m m' : mem) a, munch W m m' -> wmono psegs m m' -> 0 <= a < 2^64 -> outside W a -> eqon m m' a.
Proof. intros W m m' a MU WM Ha O. split; [apply MU; rewrite Mem.wa_unsigned by lia; exact O| apply WM]. Qed.
Lemma eqon_transT : forall (m1 m2 m3 : mem) a, eqon m1 m2 a -> eqon m2 m3 a -> eqon m1 m3 a.
Proof. intros m1 m2 m3 a [E1 W1] [E2 W2]. split; [rewrite E2; exact E1| intros X; apply W2, W1, X]. Qed.

(** a free fake-frame slot of class c stays free with one more frame of another class *)
Lemma sm_free_subT : forall L LB LF c c' F, c <> c' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (LB ++ LF) c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (LF ++ [FKBo c' F]) c.
Proof.
  intros L LB LF c c' F NE (pos & Hp & NI). exists pos. split; [exact Hp|]. intros Hin.
  apply in_app_or in Hin as [Hin|[E|[]]]; [apply NI, in_or_app; right; exact Hin|]. injection E; intros; congruence.
Qed.
Lemma sm_free2_subT : forall {rc : runConstT} L LB LF c c' F, c <> c' ->
  sm_free2A L (LB ++ LF) c -> sm_free2A L (LF ++ [FKBo c' F]) c.
Proof.
  intros rc L LB LF c c' F NE (p1 & p2 & H1 & H2 & H12 & N1 & N2). exists p1, p2.
  split; [exact H1|]. split; [exact H2|]. split; [exact H12|]. split.
  - intros Hin. apply in_app_or in Hin as [Hin|[E|[]]]; [apply N1, in_or_app; right; exact Hin|]. injection E; intros; congruence.
  - intros Hin. apply in_app_or in Hin as [Hin|[E|[]]]; [apply N2, in_or_app; right; exact Hin|]. injection E; intros; congruence.
Qed.

(** Orig/: the fake frame's 2016 bytes after the header, in the summary's cuts: 8, the arms' locals' 448, V's 648,
    136, the line's 240, 536 *)
Lemma cut6T : forall {X : Type} (j : list X),
  j = firstn 8 j ++ firstn 448 (skipn 8 j) ++ firstn 648 (skipn 456 j) ++ firstn 136 (skipn 1104 j)
      ++ firstn 240 (skipn 1240 j) ++ skipn 1480 j.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_A_S01_T_proof ()) [] "#$9#p%1p'2p200g0000S10f0O1g000PS11Q10f1!s5%jS12f1g001GS13!s0%fS14Q!s%7g002EO1!s$1S15f0O3S16g002dS17f1Q!s:'8O3f0O3g003BS19Q10f2O1Q!tQ%2!se%:g004<!s7-;f1Q12f2Q13f2Q15f1O3S1<Q17!s5-=O3S1>g004lS1?!t#+:g005W!ss-@Q1>f1f0O6!sz&<!t&/4!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%P5!#8D2!s$~!s$~!s$]S1A!sKE!s$~!s$vS1B!sKE!s$~!s$~!s$~!s$~!s$5S1CQ!#@x$D!#@D~!#@D~!#@D~!#@D~!#@D~!#@D~!#@D^C!z>5EO1!s$~!s$~!s$~!s$~!s$5S1F!#Lg%E!#Lg$GO3S1H!~m/A!sG&4!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~Q1F!#7LD!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$^S1I!#AB$JO3S1K!#AB-B!#AB~!#AB~!#AB~!#AB~!#ABQI!xLE!s$~!s$~!s$[S1L!{2%MO3S1N!#IA~!#IA~!#IA~!#IA~!#IA~!#IA~!#IA~!#IAuL!{oE!s$~!s$~!s$~!s$~!s$uS1O!#4u$PO3S1QO3S1RO3S1SO3S1TO3S1UQ1Ug006FS1V!#}E'UO2O9i205lemmapB0120g0072S1W!$#,'g007SS1X!$$E%!s,+2f1Q16O2S1YQ1YQ18!s9&3f1Q1CQ18O3S1Z!s;/FQ!$$+$E!$$+$[O3S1\!sG/A!sG&I!sG%]O3S1^!sG/B!sG&L!sG%_O3S1`!s:&O!s:%aO3S1bO3S1cO3S1d!u7$80S1e!u7-2O1pB1000S1fQ1YO2Q1!uO2Z!s|&!u?'gO3!s0$Q!$%},:Q1;Q1=!#A7%D!#93%!#gZ$O3S1hQ!$%Q-Q1@Q1hQ1=!$%D$T!s%$!wR,TO2O9!wI%Q!wD%!tI%Q!w@:ZO2S1iQ1iQ1gQ1dQ1eQ1fQ1iO2g008JS1j!sV+7f1g008hS1k!s|$5O2f0O3!sF+!v1'f0Q1SO3i211l!tX$1!v54\!v5&FQ!x,%lO3!s0$!v55G!v5&H!v5&FQ1G!v5%m!v55mQ1G!v5%S!s%$!v5,S!v54!tI%!v5;\O2S1nQ1nQ1lQ1c!v5'nO2Q!v01Q1k!sr$E!v'>RO3!u~:^!sj&AQ!zd%oO3!s0$!u~5J!u~&K!u~&AQ1J!u~%p!u~5pQ1J!u~%R!s%$!u~,R!u~4!tI%!u~;^O2S1qQ1qQ1oQ1b!u~'q!u~9AQ1I!u~>Q!u~<!}3'BQ!}C%rO3!s0$!u~5M!u~&!#BB&BQ1M!u~%s!u~5sQ1M!u~%Q!s%$!u~,Q!u~4!tI%!u~;`O2S1tQ1tQ1rQ1a!u~'t!u~9BQ1L!u~>P!u~,!#3T+aO2Q1rg009?S1u!t`&Lf0O4O6O8O2!wG$u!wx&I!s>/l!s>&F!#5i$!s>+g!s>&C!#7$$!s>&O8O2i221j!tQ$2i231X!s1$3o").
Qed.

(** Orig/: a range of length 0 at an 8-aligned address has no shadow byte (the bytes [ac_sp F, SPE) are none when
    s1 = SPE - 704; ShadowKitA.shz0_sub and shw_sub ask a positive length) *)
Lemma nshz_emptyT : forall P, 0 <= P -> P mod 8 = 0 -> nshz P 0 = 0%nat.
Proof.
  intros P P0 P8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (E : (P + 0 - 1) / 8 - P / 8 + 1 = 0) by (Z.div_mod_to_equations; lia). rewrite E. reflexivity.
Qed.
Lemma shz0_emptyT : forall m P, 0 <= P -> P mod 8 = 0 -> P <= 2^47 -> shz0 psegs m P 0.
Proof.
  intros m P P0 P8 PT. unfold shz0. rewrite (nshz_emptyT P P0 P8), shadow_of_div. cbn [repeat]. unfold SHB.
  split; [Z.div_mod_to_equations; lia|]. split; [cbn [length Z.of_nat]; Z.div_mod_to_equations; lia|].
  intros i Hi. cbn [length] in Hi. lia.
Qed.
Lemma shw_emptyT : forall m P, 0 <= P -> P mod 8 = 0 -> P <= 2^47 -> shw psegs m P 0.
Proof.
  intros m P P0 P8 PT. unfold shw. rewrite (nshz_emptyT P P0 P8), shadow_of_div. cbn [Z.of_nat]. unfold SHB.
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|]. intros i Hi. lia.
Qed.

(** a filled zero shadow window as shz0 *)
Lemma shz0_of_filledT : forall m P len lo n, shadow_of P = lo -> Z.of_nat (nshz P len) = n -> 0 <= lo -> lo + n <= 2^64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.filled m lo (lo + n) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) ->
  shz0 psegs m P len.
Proof.
  intros m P len lo n E N L0 L1 F. unfold shz0, u8ro, bytes_at. rewrite E. rewrite repeat_length. split; [lia|]. split; [lia|].
  intros i Hi. rewrite nth_error_repeat by exact Hi. unfold mrd. rewrite F; [reflexivity|].
  rewrite Mem.wa_unsigned by lia. lia.
Qed.

(** the shadow of an image range lies in the image's shadow band *)
Lemma img_shadow_rT : forall P len a, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
  shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> 2147450880 <= a < 2147450880 + AddrA.img_hi / 8.
Proof.
  intros P len a H0 H1 H2 Ha. rewrite nshz_val in Ha by lia. rewrite shadow_of_div in Ha. unfold SHB in Ha.
  Z.div_mod_to_equations. lia.
Qed.

(** shz across addresses that keep their bytes *)
Lemma shz_eqonT : forall (m m' : mem) P len, shz psegs m P len ->
  (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> eqon m m' a) -> 0 <= P -> 0 < len -> shz psegs m' P len.
Proof.
  intros m m' P len (r & LAST & U) E P0 L0. exists r. split; [exact LAST|]. unfold u8ro in *. eapply bytes_at_eqon; [exact U|].
  intros a Ha. apply E. unfold shz_bytes in Ha. rewrite length_app, repeat_length in Ha. cbn [length] in Ha.
  pose proof (nshz_pos P len P0 L0). lia.
Qed.

(** c0's bit fields as target_run computes them *)
Definition c0f_ok (c0 : Z) : bool :=
  (Z.land c0 3 =? c0 mod 4) && (Z.land (Z.shiftr c0 2) 1 =? zb (Z.testbit c0 2))
  && (Z.shiftl 1024 (Z.land (Z.land (Z.shiftr c0 2) 6) 63) =? Z.shiftl 1024 (2 * ((c0 / 8) mod 4))).
Lemma c0f_all : forallb c0f_ok (map Z.of_nat (seq 0 256)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c0_fieldsT : forall c0, 0 <= c0 < 256 ->
  Z.land c0 3 = c0 mod 4 /\ Z.land (Z.shiftr c0 2) 1 = zb (Z.testbit c0 2)
  /\ Z.shiftl 1024 (Z.land (Z.land (Z.shiftr c0 2) 6) 63) = Z.shiftl 1024 (2 * ((c0 / 8) mod 4)).
Proof.
  (*      (           ): the 256 values checked by one vm_compute (c0f_all) *)
  intros c0 H.
  pose proof (proj1 (forallb_forall _ _) c0f_all c0) as X.
  assert (IN : In c0 (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat c0). split; [lia| apply in_seq; lia]. }
  specialize (X IN). unfold c0f_ok in X.
  apply andb_prop in X as [X X3]. apply andb_prop in X as [X1 X2].
  apply Z.eqb_eq in X1. apply Z.eqb_eq in X2. apply Z.eqb_eq in X3. tauto.
Qed.

(**     (                 ): the three image-free list lemmas of         D17b/DU/Sp/U_fr_T, verbatim (also top-level in
               's r2 D17b/DU/Tr2/Pf/U_S01_T_proof.v, which an ASan text must not import: the DU image vocabulary) *)
Lemma sched_ext_firstn_skipn : forall cfg : list Z, (2 <= length cfg)%nat -> sched_ext cfg = firstn 4096 (skipn 2 cfg).
Proof.
  ltac2:(KReplay.run1z (kr_t_A_S01_T_proof ()) [] "#%twp%1p'2g0000S10g009_S11O1g00:=S12g001fS13Q13g002ES14O1O1S15g00:WS16Q11f0O2O2S17Q10Q11Q17g000PS18Q!sz$;7S19!sz$<CS1:f!t-%1GS1;!sU$3!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%U5O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$:S1<g002dS1=Q11Q15f1O3O3O3i201HpB1120f1Q12Q15Q16Q11g00=TS1>Q11O1O2O2g00>4S1?!sK'4!s9%[S1@g00?7S1Ag00?US1Bg00@:S1C!tH%Dg00@_S1EO2S1Fg00A=S1Gg00AbS1H!t]$2g00BAS1IQ!ss$BaS1J!t3$Dg0080S1K!sM$DO2S1LQ14Q1EQ!s:&EO2O<f0O4Q1Fp-0Q1>g00CCS1MO1Q10Q1MO1g00CoS1NQ!%cu%DMS1O!s3+kS1Pg00EOS1Q!s;'F:S1Rg00FYS1SQ1Sg00G9S1Tg00GYS1UQ!sQ&Q1RQ!sG$Q!sB$H=S1V!v[%HhS1W!u+,Xg00IKS1YQ!s<&EO2O4g00J2S1ZO7g00JRS1[Q1S!tO$K4!t17f2O6S1\O8g00KX!sH,TO2S1]g00L:f0f2Q1Kg00LlS1^g00MLS1_O2Q18Q!s6%lf0f2O2Q1_O3dg00NX!t`%!y&$4S1`i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__p1pB0124!wK$Ff1pB1000!yq$4f0!tL$0Q19O1Q1:Q!yn'1Q!%g>%<Q!zX'!sB+!z^$f1O2i257__arith!t?$5i262H0!s2$6!tC$!%hY$0!v+&!s4%!{10O7S1aQ11f2f0O3O2!v,&!t_-!sD$3f1O3S1b!tf9b!ta%!|<&0!t1/!sf&1!u3-!t2$!|<+3Q14O1O2Q1@Q1DQ1AQ!|,$2S1cQ1GQ!{n'Q!{i$Q!{d'Q1L!sa'!sY'!{^'!sg'!{c'c!{c%Q!{^/Q!{Y&Q!{T&Q1P!yl7Q!{69Q!{1$Q1XQ!zt,!tD+4Q1ZO7Q!zo&Q1\O8Q1]Q1`!yJ%!y>%!y5%!y,-c!y,C!vd$4!vd,S1d!wR9d!y5,!y&%!x|<!wk45!ws'!xy$3!#52%8J!tW,;Q19g00OWg00P7Q1B!s%FC!#6{>eO1f1O3!t0,!ul+f0!uT7!tn$7!zS+2!uc%!#7V$71l!u\$7!xx$!u%-!sj76!s-&2!#8>$S1f!s,%g!uj$PUQ19Q1ef1O3g00Qc!s5,O6!wa3fO1Q1gO3e!w&%i281!s1%8i291b!s1$9!vs$2i2:1zn1011270102012112:127!u0%i2;1a!s1$;!sW%!sR8f0O1!t:'<3cfg!s3$<o").
Qed.
Lemma sched_ext_short : forall cfg : list Z, (length cfg <= 2)%nat -> sched_ext cfg = [].
Proof.
  intros cfg H. destruct cfg as [|a [|b [|c e]]]; cbn in H; try lia; try reflexivity.
Qed.
Lemma firstn_min_len : forall {A} (n : nat) (l : list A), firstn n l = firstn (Nat.min n (length l)) l.
Proof.
  intros A n l. destruct (Nat.le_gt_cases n (length l)) as [LE|GT].
  - rewrite Nat.min_l by exact LE. reflexivity.
  - rewrite Nat.min_r by lia. rewrite firstn_all, firstn_all2 by lia; reflexivity.
Qed.

Section FrT.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis SMALLOC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 5.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  (* s5, r0 (hand change after the tool, with ArmStmtA r4): the       p0          had a section hypothesis here for
     the conjunct `ac_sp F <= al_top`, which is false when SPE - 32 is a multiple of 4096. ArmStmtA r4 asks
     `ac_sp F - 32 <= al_top`, which TOPB below gives by lia: the hypothesis is gone. *)

  Lemma frT_presA :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (bitmap : Z),
    let LB' : list ABase.ablock := map to_ablock LB ++ LF in
    forall (HP : AHEAPa L RNG (psa_m st) LB' m),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (ext : list byte),
    forall (LEXT : id (length ext = 4096%nat)),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 704 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 720 <= S1 <= SPE - 704),
    forall (S32' : S1 mod 16 = 0),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : AddrA.img_hi <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : id (A mod 16 = 0)),
    forall (ws : list Z),
    forall (fsv top pad : list cell),
    forall (LW : length ws = 75%nat),
    forall (N43 : nth 43 ws 0 = A + 6 + Lc),
    forall (N44 : nth 44 ws 0 = zlength content - 6 - Lc),
    forall (N57 : nth 57 ws 0 = SHB),
    forall (FSZ : cells_size fsv = 104%nat),
    forall (TSZ : Z.of_nat (cells_size top) = SPE - (S1 + 704)),
    forall (EQP : fsv ++ top = pad ++ saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (2 ^ 17 + 1024)))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH3 : id (shadow_of (S1 - 4112) + 514 = shadow_of S1)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (2 ^ 17 + 1024)) <= shadow_of (S1 - 2 ^ 17))),
    forall (SH8 : id (shadow_of S1 + 88 <= shadow_of SPE)),
    forall (SH9 : id (shadow_of (S1 - 2 ^ 17) + 15872 = shadow_of (S1 - 4096))),
    forall (Fr : Z),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + 11571200 / 8)),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= 17594333495296)),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of S1 <= Fr)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (ws1 : list Z),
    forall (LW1 : length ws1 = 75%nat),
    forall (N70 : nth 70 ws1 0 = Fr),
    forall (N57b : nth 57 ws1 0 = SHB),
    forall (N43' : nth 43 ws1 0 = nth 43 ws 0),
    forall (N44' : nth 44 ws1 0 = nth 44 ws 0),
    let config : list Z := hdr_config Lc content in
    let payload : list Z := hdr_payload Lc content in
    forall (CLEN : length config = Z.to_nat Lc),
    forall (BK' : id (AddrA.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    forall (BLK : id (A + cap <= ATOP /\ 0 <= cap /\ 0 <= Lc /\ 6 + Lc <= cap /\ AddrA.img_hi <= A /\ (A + cap <= Fr \/ Fr + 2048 <= A) /\ (A + cap <= 2147450880 \/ 17594333495296 <= A))),
    forall (BL5 : AddrA.img_hi <= A),
    forall (SCB : shadow_of (A + 2) + 1 <= lo),
    forall (ws2 : list Z),
    forall (LW2 : length ws2 = 75%nat),
    forall (N45 : nth 45 ws2 0 = t2_seedA Lc (map (Z_to_bv 8) config)),
    forall (N7b : nth 7 ws2 0 = Fr),
    forall (N41b : nth 41 ws2 0 = A + 2),
    forall (N5b : nth 5 ws2 0 = shadow_of Fr + 60),
    forall (N70b : nth 70 ws2 0 = nth 70 ws1 0),
    forall (N57c : nth 57 ws2 0 = SHB),
    forall (N43b : nth 43 ws2 0 = nth 43 ws1 0),
    forall (N44b : nth 44 ws2 0 = nth 44 ws1 0),
    let R : Z -> Prop :=  fun a : Z => 0 <= a < AddrA.img_hi /\ ~ AddrA.d_tramp_ext <= a < AddrA.d_tramp_ext + 4096 /\ ~ AddrA.d_tramp_armed + 16 <= a < AddrA.d_tramp_armed + 24 /\ a <> AddrA.d_dsl_alloc_armed /\ a <> AddrA.d_fa_ready \/ 2147450880 <= a < 2147450880 + AddrA.img_hi / 8 \/ ABase.in_block LB' a \/ SPE <= a < 2 ^ 47 \/ (exists a' : Z, SPE <= a' < 2 ^ 47 /\ a = shadow_of a') \/ exists a' : Z, ABase.in_fake LB' a' /\ a = shadow_of a' in
    forall (IH8 : 8 * (AddrA.img_hi / 8) <= AddrA.img_hi < 8 * (AddrA.img_hi / 8) + 8),
    forall (SX1 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    forall (SX2 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of SPE)),
    forall (SX3 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of lo)),
    forall (SX4 : id (shadow_of lo <= shadow_of (S1 - 4112))),
    forall (SX5 : id (shadow_of Fr + 256 <= shadow_of SPE)),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of lo)),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    let c0v : Z := t2_c0A Lc (map (Z_to_bv 8) config) in
    forall (CLEN' : Z.of_nat (length config) = Lc),
    forall (rest : list byte),
    forall (LR5 : id (length rest = (4096 - length (sched_ext config))%nat)),
    forall (W5 :  forall A' k : Z, 0 <= A' -> A' + k <= AddrA.img_hi -> 0 <= k -> ~ (A' < AddrA.d_tramp_ext + 4096 /\ AddrA.d_tramp_ext < A' + k) -> ~ (A' < AddrA.d_tramp_armed + 24 /\ AddrA.d_tramp_armed + 16 < A' + k) -> disjoint_from [(S1 - (16 + 4096), S1); (shadow_of (S1 - (16 + 4096)), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24)] A' k),
    forall (C0V : 0 <= c0v < 256),
    forall (m6 : mem),
    forall (KEEP : forall a : Z, 0 <= a < 2 ^ 64 -> R a -> eqon m m6 a),
    let WA : list (Z * Z) :=  [(S1 - 4112, SPE); (ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + 11571200 / 8); (shadow_of (S1 - 4112), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24); (AddrA.d_dsl_alloc_armed, AddrA.d_dsl_alloc_armed + 1); (AddrA.d_fa_ready, AddrA.d_fa_ready + 1)] in
    forall (DWA :  forall A' k : Z, 0 <= A' -> 0 <= k -> A' + k <= 2147450880 + AddrA.img_hi / 8 -> A' + k <= AddrA.img_hi \/ 2147450880 <= A' -> A' + k <= AddrA.d_tramp_ext \/ AddrA.d_tramp_ext + 4096 <= A' -> A' + k <= AddrA.d_tramp_armed + 16 \/ AddrA.d_tramp_armed + 24 <= A' -> A' + k <= AddrA.d_dsl_alloc_armed \/ AddrA.d_dsl_alloc_armed + 1 <= A' -> A' + k <= AddrA.d_fa_ready \/ AddrA.d_fa_ready + 1 <= A' -> disjoint_from WA A' k),
    forall (HP6 : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ LF ++ [FKBo A_TR_FKC Fr]) m6),
    forall (PLEN : zlength payload = zlength content - 6 - Lc),
    forall (C0E : c0v = nth 0 config 0),
    forall (C0R : 0 <= nth 0 config 0 < 256),
    forall (CB1 : Z.land (nth 0 config 0) 3 = nth 0 config 0 mod 4),
    forall (CB2 : Z.land (nth 0 config 0 ≫ 2) 1 = zb (Z.testbit (nth 0 config 0) 2)),
    forall (CB3 : 1024 ≪ Z.land (Z.land (nth 0 config 0 ≫ 2) 6) 63 = 1024 ≪ (2 * ((nth 0 config 0 / 8) mod 4))),
    forall (SVF : shadow_of (Fr + 480) = shadow_of Fr + 60),
    presFA AI {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Fr; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Fr]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} (winFA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Fr; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Fr]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE) m m6.
  Proof.
    intros L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m st LB LF p A cap Lc content AB lo bitmap LB' HP CL CAP L0 L6 CAP8 EBM ext LEXT SPE SAB AB47 TL1 LO SP0 RA1 SP16 ESP RSP SPA S1 S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH8 SH9 Fr F0 F64 FLO FHI D8F D8K SF1 SF2 SF3 SF4 FSEP ESH ws1 LW1 N70 N57b N43' N44' config payload CLEN BK' LCC DJF BLK BL5 SCB ws2 LW2 N45 N7b N41b N5b N70b N57c N43b N44b R IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 c0v CLEN' rest LR5 W5 C0V m6 KEEP WA DWA HP6 PLEN C0E C0R CB1 CB2 CB3 SVF. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    intros a Ha C. unfold aclientA, winFA in C. cbn [ac_sp ac_s1 ac_lb ac_fk ac_fr] in C. unfold A_TRF_SIZE in C.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in C.
    destruct C as [[C1 NW]|[(b & Hb & C)|[(b & Hb & C & NW)|[(C & NA)|(a' & [C|(b & Hb & C)] & NW & ->)]]]].
    - apply KEEP; [exact Ha|]. right; right; right; left. clear - C1 NW. lia.
    - apply KEEP; [exact Ha|]. right; right; left. exists (to_ablock b).
      split; [subst LB'; apply in_or_app; left; apply in_map; exact Hb| destruct b as [[q A0] k0]; exact C].
    - apply in_app_or in Hb as [Hb|[<-|[]]].
      + apply KEEP; [exact Ha|]. right; right; left. exists b. split; [subst LB'; apply in_or_app; right; exact Hb| exact C].
      + exfalso. apply NW. right. cbn in C. lia.
    - apply KEEP; [exact Ha|]. left. destruct C as (iv & IN & I1 & I2).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as X1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as X0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X1. unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA.
      clear - X0 X1 I1 I2 NA. repeat split; lia.
    - apply KEEP; [exact Ha|]. right; right; right; right; left. exists a'. split; [clear - C NW; lia| reflexivity].
    - apply in_app_or in Hb as [Hb|[<-|[]]].
      + destruct b as [[q|cl] A0 k0].
        * cbn [ab_addr ab_size] in C.
          destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A0 k0 a' HP (in_or_app _ _ _ (or_intror Hb)) HP6
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hb)))) C) as [E W].
          split; [exact E| intros _; exact W].
        * apply KEEP; [exact Ha|]. right; right; right; right; right. exists a'.
          split; [exists cl, A0, k0; split; [subst LB'; apply in_or_app; right; exact Hb| exact C]| reflexivity].
      + exfalso. apply NW. right. cbn in C. lia.
  Qed.

  Lemma frT_sprivA :
    forall (L : ABase.alayout),
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
    forall (m : mem),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (bitmap : Z),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (ext : list byte),
    forall (LEXT : id (length ext = 4096%nat)),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (SZS : stk_shz0 psegs m SPE TR_STACK_A),
    forall (SWS : stk_shw psegs m SPE TR_STACK_A),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 704 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 720 <= S1 <= SPE - 704),
    forall (S32' : S1 mod 16 = 0),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : AddrA.img_hi <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : id (A mod 16 = 0)),
    forall (m1 : mem),
    forall (ws : list Z),
    forall (fsv top pad : list cell),
    forall (LW : length ws = 75%nat),
    forall (N43 : nth 43 ws 0 = A + 6 + Lc),
    forall (N44 : nth 44 ws 0 = zlength content - 6 - Lc),
    forall (N57 : nth 57 ws 0 = SHB),
    forall (FSZ : cells_size fsv = 104%nat),
    forall (TSZ : Z.of_nat (cells_size top) = SPE - (S1 + 704)),
    forall (EQP : fsv ++ top = pad ++ saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra),
    forall (FSV : rw_cells psegs m1 (S1 + 600) fsv),
    forall (TOPC : rw_cells psegs m1 (S1 + 704) top),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (2 ^ 17 + 1024)))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH3 : id (shadow_of (S1 - 4112) + 514 = shadow_of S1)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (2 ^ 17 + 1024)) <= shadow_of (S1 - 2 ^ 17))),
    forall (SH8 : id (shadow_of S1 + 88 <= shadow_of SPE)),
    forall (SH9 : id (shadow_of (S1 - 2 ^ 17) + 15872 = shadow_of (S1 - 4096))),
    forall (STm : forall m' : mem, wmono psegs m m' -> stk psegs m' lo SPE),
    forall (Fr : Z),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + 11571200 / 8)),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= 17594333495296)),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of S1 <= Fr)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m3 : mem),
    forall (ws1 : list Z),
    forall (LW1 : length ws1 = 75%nat),
    forall (N70 : nth 70 ws1 0 = Fr),
    forall (N57b : nth 57 ws1 0 = SHB),
    forall (N43' : nth 43 ws1 0 = nth 43 ws 0),
    forall (N44' : nth 44 ws1 0 = nth 44 ws 0),
    forall (SHA3 : rw_cells psegs m3 (shadow_of Fr) fksh_hd_cells),
    forall (SHL3 : rw_cells psegs m3 (shadow_of Fr + 4) fkloc_shcells),
    forall (SHR3 : rw_cells psegs m3 (shadow_of Fr + A_FKSH_TL) fksh_tl_cells),
    let config : list Z := hdr_config Lc content in
    let payload : list Z := hdr_payload Lc content in
    forall (CLEN : length config = Z.to_nat Lc),
    forall (BK' : id (AddrA.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    forall (BLK : id (A + cap <= ATOP /\ 0 <= cap /\ 0 <= Lc /\ 6 + Lc <= cap /\ AddrA.img_hi <= A /\ (A + cap <= Fr \/ Fr + 2048 <= A) /\ (A + cap <= 2147450880 \/ 17594333495296 <= A))),
    forall (BL5 : AddrA.img_hi <= A),
    forall (SCB : shadow_of (A + 2) + 1 <= lo),
    forall (ws2 : list Z),
    forall (LW2 : length ws2 = 75%nat),
    forall (N45 : nth 45 ws2 0 = t2_seedA Lc (map (Z_to_bv 8) config)),
    forall (N7b : nth 7 ws2 0 = Fr),
    forall (N41b : nth 41 ws2 0 = A + 2),
    forall (N5b : nth 5 ws2 0 = shadow_of Fr + 60),
    forall (N70b : nth 70 ws2 0 = nth 70 ws1 0),
    forall (N57c : nth 57 ws2 0 = SHB),
    forall (N43b : nth 43 ws2 0 = nth 43 ws1 0),
    forall (N44b : nth 44 ws2 0 = nth 44 ws1 0),
    forall (IH8 : 8 * (AddrA.img_hi / 8) <= AddrA.img_hi < 8 * (AddrA.img_hi / 8) + 8),
    forall (SX1 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    forall (SX2 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of SPE)),
    forall (SX3 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of lo)),
    forall (SX4 : id (shadow_of lo <= shadow_of (S1 - 4112))),
    forall (SX5 : id (shadow_of Fr + 256 <= shadow_of SPE)),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of lo)),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    let c0v : Z := t2_c0A Lc (map (Z_to_bv 8) config) in
    forall (CLEN' : Z.of_nat (length config) = Lc),
    forall (rest : list byte),
    forall (LR5 : id (length rest = (4096 - length (sched_ext config))%nat)),
    forall (W5 :  forall A' k : Z, 0 <= A' -> A' + k <= AddrA.img_hi -> 0 <= k -> ~ (A' < AddrA.d_tramp_ext + 4096 /\ AddrA.d_tramp_ext < A' + k) -> ~ (A' < AddrA.d_tramp_armed + 24 /\ AddrA.d_tramp_armed + 16 < A' + k) -> disjoint_from [(S1 - (16 + 4096), S1); (shadow_of (S1 - (16 + 4096)), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24)] A' k),
    forall (C0V : 0 <= c0v < 256),
    forall (m6 : mem),
    forall (FL6 : rw_cells psegs m6 S1 (aflo_cells Fr (t3_TA ws2 (A + 2) Lc c0v) (t3_XA ws2) ++ zcells [nth 71 ws2 0; nth 72 ws2 0; nth 73 ws2 0; nth 74 ws2 0])),
    forall (KF : forall a : Z, Fr <= a < Fr + 2048 \/ shadow_of Fr <= a < shadow_of Fr + 256 -> eqon m3 m6 a),
    forall (KS : forall a : Z, S1 + 600 <= a < SPE -> eqon m1 m6 a),
    forall (WM06 : wmono psegs m m6),
    let WA : list (Z * Z) :=  [(S1 - 4112, SPE); (ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + 11571200 / 8); (shadow_of (S1 - 4112), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24); (AddrA.d_dsl_alloc_armed, AddrA.d_dsl_alloc_armed + 1); (AddrA.d_fa_ready, AddrA.d_fa_ready + 1)] in
    forall (MUA : munch WA m m6),
    forall (DWA :  forall A' k : Z, 0 <= A' -> 0 <= k -> A' + k <= 2147450880 + AddrA.img_hi / 8 -> A' + k <= AddrA.img_hi \/ 2147450880 <= A' -> A' + k <= AddrA.d_tramp_ext \/ AddrA.d_tramp_ext + 4096 <= A' -> A' + k <= AddrA.d_tramp_armed + 16 \/ AddrA.d_tramp_armed + 24 <= A' -> A' + k <= AddrA.d_dsl_alloc_armed \/ AddrA.d_dsl_alloc_armed + 1 <= A' -> A' + k <= AddrA.d_fa_ready \/ AddrA.d_fa_ready + 1 <= A' -> disjoint_from WA A' k),
    forall (HDR6 :  rw_cells psegs m6 Fr [C8 (wz A_TR_MAGIC); C8 (wz A_TR_DESC); C8 (wz A_TARGET_RUN); CB 8 (firstn 8 junk); CB 448 (firstn 448 (skipn 8 junk)); CB 648 (firstn 648 (skipn 448 (skipn 8 junk))); CB 136 (firstn 136 (skipn 648 (skipn 448 (skipn 8 junk)))); CB 240 (firstn 240 (skipn 136 (skipn 648 (skipn 448 (skipn 8 junk))))); CB 536 (firstn 536 (skipn 240 (skipn 136 (skipn 648 (skipn 448 (skipn 8 junk)))))); C8 (wz (AFake_iface.fflag L 5 Fr))]),
    forall (PLEN : zlength payload = zlength content - 6 - Lc),
    forall (C0E : c0v = nth 0 config 0),
    forall (C0R : 0 <= nth 0 config 0 < 256),
    forall (CB1 : Z.land (nth 0 config 0) 3 = nth 0 config 0 mod 4),
    forall (CB2 : Z.land (nth 0 config 0 ≫ 2) 1 = zb (Z.testbit (nth 0 config 0) 2)),
    forall (CB3 : 1024 ≪ Z.land (Z.land (nth 0 config 0 ≫ 2) 6) 63 = 1024 ≪ (2 * ((nth 0 config 0 / 8) mod 4))),
    forall (SVF : shadow_of (Fr + 480) = shadow_of Fr + 60),
    sprivXA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Fr; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Fr]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE (t3_TA ws2 (A + 2) Lc c0v) {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} m6.
  Proof.
    intros L ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m LB LF p A cap Lc content AB lo bitmap CL CAP L0 L6 CAP8 EBM ext LEXT SPE SAB AB47 TL1 LO SP0 SZS SWS RA1 SP16 ESP RSP SPA S1 S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM m1 ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP FSV TOPC D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH8 SH9 STm Fr F0 F64 FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 FSEP ESH m3 ws1 LW1 N70 N57b N43' N44' SHA3 SHL3 SHR3 config payload CLEN BK' LCC DJF BLK BL5 SCB ws2 LW2 N45 N7b N41b N5b N70b N57c N43b N44b IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 c0v CLEN' rest LR5 W5 C0V m6 FL6 KF KS WM06 WA MUA DWA HDR6 PLEN C0E C0R CB1 CB2 CB3 SVF. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m6 S1 _ _) FL6) as [FLO6 FHI6].
    rewrite aflo_cells_size in FHI6.
    assert (TOPV : SPE - (S1 + 704) = 0 \/ SPE - (S1 + 704) = 16)
      by (clear - TS S32 SP16; unfold id in *; Z.div_mod_to_equations; lia).
    eapply (sprivXA_close _ SPE _ (t3_XA ws2) (wz (nth 71 ws2 0)) (wz (nth 72 ws2 0)) (wz (nth 73 ws2 0)) (wz (nth 74 ws2 0))
              fsv _ m6 FSZ).
    - (* aframeA *)
      apply aframe_ofA; cbn [ac_s1 ac_fr].
      + exact FLO6.
      + change (rw_cells psegs m6 (S1 + 568) (zcells [nth 71 ws2 0; nth 72 ws2 0; nth 73 ws2 0; nth 74 ws2 0] ++ fsv)).
        apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m6 (S1 + 568) _ _)).
        split; [exact FHI6|].
        assert (FSV6 : rw_cells psegs m6 (S1 + 600) fsv)
          by (eapply rw_cells_eqon; [exact FSV| intros a Ha; apply KS; rewrite FSZ in Ha; lia]).
        replace (S1 + 600) with (S1 + 568 + 32) in FSV6 by lia. exact FSV6.
    - (* sprestA *)
      unfold sprestA, fkprivA, A_TR_LINE, A_FKSH_TL. cbn [ac_s1 ac_sp ac_fr ac_L]. unfold A_TRF_SIZE.
      split.
      { exists top, pad. split; [exact TSZ|]. split; [exact EQP|].
        eapply rw_cells_eqon; [exact TOPC| intros a Ha; apply KS; rewrite TSZ in Ha; lia]. }
      split.
      { split; [exact (ASpKitB.rw_cells_takeB _ _ _ 3 HDR6)|].
        pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 3 HDR6)) as P3.
        pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 6 HDR6)) as P6.
        pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 7 HDR6)) as P7.
        pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 8 HDR6)) as P8.
        pose proof (ASpKitB.rw_cells_skipB _ _ _ 9 HDR6) as P9.
        szvm P3. szvm P6. szvm P7. szvm P8. szvm P9. cbn [firstn skipn] in P3, P6, P7, P8, P9.
        split; [eexists; exact P3|]. split; [eexists; exact P6|]. split; [eexists; exact P7|]. split; [eexists; exact P8|].
        split; [exact P9|].
        split; [eapply rw_cells_eqon; [exact SHA3| intros a Ha; apply KF; right; cbn in Ha; lia]|].
        eapply rw_cells_eqon; [exact SHR3| intros a Ha; apply KF; right; cbn in Ha; lia]. }
      split.
      { destruct TOPV as [E0|E16].
        - rewrite E0. apply shz0_emptyT; [lia| clear - S32; unfold id in *; Z.div_mod_to_equations; lia| lia].
        - rewrite E16. unfold stk_shz0 in SZS. eapply shz0_munchA; [| exact MUA|].
          + exact (shz0_sub psegs m (SPE - (1024 + (2^17))) (1024 + (2^17)) (S1 + 704) 16 ltac:(first [ (clear - E16 TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - E16 TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - E16 TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ])
                     ltac:(first [ (clear - E16 TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - E16 TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) SZS).
          + assert (NF' : shadow_of (S1 + 704) + Z.of_nat (nshz (S1 + 704) 16) = shadow_of SPE
                          /\ shadow_of S1 + 88 = shadow_of (S1 + 704))
              by (rewrite nshz_val by lia; rewrite !shadow_of_div; clear - E16 SP16 S32; unfold id in *; Z.div_mod_to_equations; lia).
            subst WA. cbn [disjoint_from]. unfold id in FAK'.
            clear - NF' FAK' SX2 SX3 SX4 SX6 SH2 SH3 SH8 SPH TS LO TL1 AL LY8. unfold id in *. repeat split; try exact I; lia. }
      split; [eapply stk_subloT; [exact (STm _ WM06)| lia]|].
      destruct TOPV as [E0|E16].
      + rewrite E0. apply shw_emptyT; [lia| clear - S32; unfold id in *; Z.div_mod_to_equations; lia| lia].
      + rewrite E16. unfold stk_shw, shw in *. eapply wr_at_transport; [| exact WM06].
        exact (shw_sub psegs m (SPE - (1024 + (2^17))) (1024 + (2^17)) (S1 + 704) 16 ltac:(first [ (clear - E16 TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - E16 TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - E16 TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ])
                 ltac:(first [ (clear - E16 TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - E16 TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) SWS).
    - (* afkA *)
      unfold afkA, A_FK_LOC, A_FK_LOCSZ. cbn [ac_fr].
      pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 4 HDR6)) as P4.
      szvm P4. cbn [firstn skipn] in P4.
      split; [eexists; exact P4|].
      eapply rw_cells_eqon; [exact SHL3| intros a Ha; apply KF; right; rewrite fkloc_shcells_size in Ha; lia].
  Qed.

  Lemma frT_repheadA :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (errv : word),
    forall (bitmap : Z),
    let LB' : list ABase.ablock := map to_ablock LB ++ LF in
    forall (BA : bytes_at psegs m A (map (Z_to_bv 8) content)),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (AEFa : rw_cells psegs m AddrA.d_tramp_armed [C1 (Z_to_bv 8 1)]),
    forall (AEFb : rw_cells psegs m (AddrA.d_tramp_armed + 4) [C4 (wz bitmap); C4 (wz 0)]),
    forall (ext : list byte),
    forall (LEXT : id (length ext = 4096%nat)),
    forall (IH0 : rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (SCI0 : rw_cells psegs m AddrA.d_sc_in [C8 (wz 0)]),
    forall (SCO0 : rw_cells psegs m AddrA.d_sc_out [C8 (wz 0)]),
    forall (SCD0 : rw_cells psegs m AddrA.d_sc_dict [C8 (wz 0)]),
    forall (SCW0 : rw_cells psegs m AddrA.d_sc_win [C8 (wz 0)]),
    forall (AUX : rauxv_okA m AB),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (UP : astdout_ptr_cells m),
    forall (SO : stdout_file m (psa_so st)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZS : stk_shz0 psegs m SPE TR_STACK_A),
    forall (SWS : stk_shw psegs m SPE TR_STACK_A),
    forall (GLOB : glob_shzA m),
    forall (GLOBS : glob_shzS m),
    forall (SHWD : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)),
    forall (PENV : PenvA.penvA_m m),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 704 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 720 <= S1 <= SPE - 704),
    forall (S32' : S1 mod 16 = 0),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : AddrA.img_hi <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (INB' : In (HB p A cap) LB'),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : id (A mod 16 = 0)),
    forall (ws : list Z),
    forall (fsv top pad : list cell),
    forall (LW : length ws = 75%nat),
    forall (N43 : nth 43 ws 0 = A + 6 + Lc),
    forall (N44 : nth 44 ws 0 = zlength content - 6 - Lc),
    forall (N57 : nth 57 ws 0 = SHB),
    forall (FSZ : cells_size fsv = 104%nat),
    forall (TSZ : Z.of_nat (cells_size top) = SPE - (S1 + 704)),
    forall (EQP : fsv ++ top = pad ++ saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (2 ^ 17 + 1024)))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH3 : id (shadow_of (S1 - 4112) + 514 = shadow_of S1)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (2 ^ 17 + 1024)) <= shadow_of (S1 - 2 ^ 17))),
    forall (SH7 : Z.of_nat (nshz (S1 - 4112) 4112) = 514),
    forall (SH8 : id (shadow_of S1 + 88 <= shadow_of SPE)),
    forall (SH9 : id (shadow_of (S1 - 2 ^ 17) + 15872 = shadow_of (S1 - 4096))),
    forall (STm : forall m' : mem, wmono psegs m m' -> stk psegs m' lo SPE),
    forall (Fr : Z),
    forall (m2 : mem),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (SWF : shw psegs m2 Fr 2048),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + 11571200 / 8)),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= 17594333495296)),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of S1 <= Fr)),
    forall (RFK2 : rng RNG (shadow_of (ABase.al_fake L)) (11571200 / 8)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m3 : mem),
    forall (ws1 : list Z),
    forall (LW1 : length ws1 = 75%nat),
    forall (N70 : nth 70 ws1 0 = Fr),
    forall (N57b : nth 57 ws1 0 = SHB),
    forall (N43' : nth 43 ws1 0 = nth 43 ws 0),
    forall (N44' : nth 44 ws1 0 = nth 44 ws 0),
    forall (VF3 : MemFill.filled m3 (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) (MemFill.ms_bb 0)),
    forall (WM3 : wmono psegs m2 m3),
    let config : list Z := hdr_config Lc content in
    let payload : list Z := hdr_payload Lc content in
    forall (CLEN : length config = Z.to_nat Lc),
    forall (CFGB : bytes_at psegs m (A + 2) (map (Z_to_bv 8) config)),
    forall (BK' : id (AddrA.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    forall (BLK : id (A + cap <= ATOP /\ 0 <= cap /\ 0 <= Lc /\ 6 + Lc <= cap /\ AddrA.img_hi <= A /\ (A + cap <= Fr \/ Fr + 2048 <= A) /\ (A + cap <= 2147450880 \/ 17594333495296 <= A))),
    forall (BL5 : AddrA.img_hi <= A),
    forall (SCB : shadow_of (A + 2) + 1 <= lo),
    forall (m4 : mem),
    forall (ws2 : list Z),
    forall (LW2 : length ws2 = 75%nat),
    forall (N45 : nth 45 ws2 0 = t2_seedA Lc (map (Z_to_bv 8) config)),
    forall (N7b : nth 7 ws2 0 = Fr),
    forall (N41b : nth 41 ws2 0 = A + 2),
    forall (N5b : nth 5 ws2 0 = shadow_of Fr + 60),
    forall (N70b : nth 70 ws2 0 = nth 70 ws1 0),
    forall (N57c : nth 57 ws2 0 = SHB),
    forall (N43b : nth 43 ws2 0 = nth 43 ws1 0),
    forall (N44b : nth 44 ws2 0 = nth 44 ws1 0),
    forall (WM4 : wmono psegs m3 m4),
    let R : Z -> Prop :=  fun a : Z => 0 <= a < AddrA.img_hi /\ ~ AddrA.d_tramp_ext <= a < AddrA.d_tramp_ext + 4096 /\ ~ AddrA.d_tramp_armed + 16 <= a < AddrA.d_tramp_armed + 24 /\ a <> AddrA.d_dsl_alloc_armed /\ a <> AddrA.d_fa_ready \/ 2147450880 <= a < 2147450880 + AddrA.img_hi / 8 \/ ABase.in_block LB' a \/ SPE <= a < 2 ^ 47 \/ (exists a' : Z, SPE <= a' < 2 ^ 47 /\ a = shadow_of a') \/ exists a' : Z, ABase.in_fake LB' a' /\ a = shadow_of a' in
    forall (IH8 : 8 * (AddrA.img_hi / 8) <= AddrA.img_hi < 8 * (AddrA.img_hi / 8) + 8),
    forall (SX1 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    forall (SX2 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of SPE)),
    forall (SX3 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of lo)),
    forall (SX4 : id (shadow_of lo <= shadow_of (S1 - 4112))),
    forall (SX5 : id (shadow_of Fr + 256 <= shadow_of SPE)),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of lo)),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    let c0v : Z := t2_c0A Lc (map (Z_to_bv 8) config) in
    forall (CLEN' : Z.of_nat (length config) = Lc),
    forall (m5 : mem),
    forall (WM5 : wmono psegs m4 m5),
    forall (SZK5 : stk_shz0 psegs m5 S1 (16 + 4096)),
    forall (LC5 : rw_cells psegs m5 (AddrA.d_tramp_armed + 16) [C8 (wz (zlength (sched_ext config)))]),
    forall (rest : list byte),
    forall (LR5 : id (length rest = (4096 - length (sched_ext config))%nat)),
    forall (EX5 : rw_cells psegs m5 AddrA.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]),
    forall (W5 :  forall A' k : Z, 0 <= A' -> A' + k <= AddrA.img_hi -> 0 <= k -> ~ (A' < AddrA.d_tramp_ext + 4096 /\ AddrA.d_tramp_ext < A' + k) -> ~ (A' < AddrA.d_tramp_armed + 24 /\ AddrA.d_tramp_armed + 16 < A' + k) -> disjoint_from [(S1 - (16 + 4096), S1); (shadow_of (S1 - (16 + 4096)), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24)] A' k),
    forall (C0V : 0 <= c0v < 256),
    forall (m6 : mem),
    forall (ARM6 : rw_cells psegs m6 AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 0)]),
    forall (FAR6 : rw_cells psegs m6 AddrA.d_fa_ready [C1 (Z_to_bv 8 1)]),
    forall (MU6 : munch [(S1, S1 + 568); (AddrA.d_dsl_alloc_armed, AddrA.d_dsl_alloc_armed + 1); (AddrA.d_fa_ready, AddrA.d_fa_ready + 1)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (MI6 : mem_inv psegs m6),
    forall (KEEP : forall a : Z, 0 <= a < 2 ^ 64 -> R a -> eqon m m6 a),
    forall (KF : forall a : Z, Fr <= a < Fr + 2048 \/ shadow_of Fr <= a < shadow_of Fr + 256 -> eqon m3 m6 a),
    forall (WM06 : wmono psegs m m6),
    let WA : list (Z * Z) :=  [(S1 - 4112, SPE); (ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + 11571200 / 8); (shadow_of (S1 - 4112), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24); (AddrA.d_dsl_alloc_armed, AddrA.d_dsl_alloc_armed + 1); (AddrA.d_fa_ready, AddrA.d_fa_ready + 1)] in
    forall (MUA : munch WA m m6),
    forall (DWA :  forall A' k : Z, 0 <= A' -> 0 <= k -> A' + k <= 2147450880 + AddrA.img_hi / 8 -> A' + k <= AddrA.img_hi \/ 2147450880 <= A' -> A' + k <= AddrA.d_tramp_ext \/ AddrA.d_tramp_ext + 4096 <= A' -> A' + k <= AddrA.d_tramp_armed + 16 \/ AddrA.d_tramp_armed + 24 <= A' -> A' + k <= AddrA.d_dsl_alloc_armed \/ AddrA.d_dsl_alloc_armed + 1 <= A' -> A' + k <= AddrA.d_fa_ready \/ AddrA.d_fa_ready + 1 <= A' -> disjoint_from WA A' k),
    forall (HP6 : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ LF ++ [FKBo A_TR_FKC Fr]) m6),
    forall (HDR6 :  rw_cells psegs m6 Fr [C8 (wz A_TR_MAGIC); C8 (wz A_TR_DESC); C8 (wz A_TARGET_RUN); CB 8 (firstn 8 junk); CB 448 (firstn 448 (skipn 8 junk)); CB 648 (firstn 648 (skipn 448 (skipn 8 junk))); CB 136 (firstn 136 (skipn 648 (skipn 448 (skipn 8 junk)))); CB 240 (firstn 240 (skipn 136 (skipn 648 (skipn 448 (skipn 8 junk))))); CB 536 (firstn 536 (skipn 240 (skipn 136 (skipn 648 (skipn 448 (skipn 8 junk)))))); C8 (wz (AFake_iface.fflag L 5 Fr))]),
    forall (PLEN : zlength payload = zlength content - 6 - Lc),
    forall (C0E : c0v = nth 0 config 0),
    forall (C0R : 0 <= nth 0 config 0 < 256),
    forall (CB1 : Z.land (nth 0 config 0) 3 = nth 0 config 0 mod 4),
    forall (CB2 : Z.land (nth 0 config 0 ≫ 2) 1 = zb (Z.testbit (nth 0 config 0) 2)),
    forall (CB3 : 1024 ≪ Z.land (Z.land (nth 0 config 0 ≫ 2) 6) 63 = 1024 ≪ (2 * ((nth 0 config 0 / 8) mod 4))),
    forall (SVF : shadow_of (Fr + 480) = shadow_of Fr + 60),
    forall (NVF : Z.of_nat (nshz (Fr + 480) 648) = 81),
    RepHeadA AI glob_shzA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Fr; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Fr]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG (init_dstate (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) bitmap config payload) st m6.
  Proof.
    intros L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m st LB LF p A cap Lc content AB lo errv bitmap LB' BA CL CAP L0 L6 CAP8 EBM AEFa AEFb ext LEXT IH0 SCI0 SCO0 SCD0 SCW0 AUX SPE SAB AB47 TL1 LO SP0 ERR UP SO RTC SZS SWS GLOB GLOBS SHWD PENV RA1 SP16 ESP RSP SPA S1 S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH7 SH8 SH9 STm Fr m2 F0 F64 FLO FHI SWF junk D8F D8K SF1 SF2 SF3 SF4 FSEP RFK2 ESH m3 ws1 LW1 N70 N57b N43' N44' VF3 WM3 config payload CLEN CFGB BK' LCC DJF BLK BL5 SCB m4 ws2 LW2 N45 N7b N41b N5b N70b N57c N43b N44b WM4 R IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 c0v CLEN' m5 WM5 SZK5 LC5 rest LR5 EX5 W5 C0V m6 ARM6 FAR6 MU6 WM6 MI6 KEEP KF WM06 WA MUA DWA HP6 HDR6 PLEN C0E C0R CB1 CB2 CB3 SVF NVF. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold RepHeadA, V_A, A_V_OFF, A_V_SIZE. cbn [ac_fr ac_L ac_lb ac_fk].
    pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 5 HDR6)) as VJ6.
    szvm VJ6. cbn [firstn skipn] in VJ6.
    split; [eexists; split; [exact VJ6| reflexivity]|].
    split.
    { assert (VS3 : shz0 psegs m3 (Fr + 480) 648)
        by (eapply (shz0_of_filledT m3 (Fr + 480) 648 (shadow_of Fr + 60) 81); [exact SVF| exact NVF
              | clear - SF1 SF2; unfold id in *; lia| clear - SF3 SF4; unfold id in *; lia| exact VF3]).
      eapply shz0_eqon; [exact VS3|]. intros a Ha. apply KF. right. rewrite SVF, NVF in Ha. lia. }
    split.
    { unfold statics0A. split; [exists 0; split; [lia| exact ARM6]|]. split; [exact FAR6|].
      split; [eapply rw_cells_munchD; [exact IH0| exact MUA| apply DWA; cbn; lia]|].
      split; [eapply rw_cells_munchD; [exact SCI0| exact MUA| apply DWA; cbn; lia]|].
      split; [eapply rw_cells_munchD; [exact SCO0| exact MUA| apply DWA; cbn; lia]|].
      split; [eapply rw_cells_munchD; [exact SCD0| exact MUA| apply DWA; cbn; lia]|].
      eapply rw_cells_munchD; [exact SCW0| exact MUA| apply DWA; cbn; lia]. }
    split; [exact HP6|].
    split.
    { (* BaseA *)
      assert (KIS : forall P len a, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
                      shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> eqon m m6 a).
      { intros P len a H0 H1 H2 Ha. pose proof (img_shadow_rT P len a H0 H1 H2 Ha) as X.
        apply KEEP; [clear - X IH8; lia| right; left; exact X]. }
      exists errv.
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT.
        cbn [d_sched32 d_alloc_n d_cfg d_prog init_dstate fresh_dstate].
        split; [eapply rw_cells_munchD; [exact AEFa| exact MUA| apply DWA; cbn; lia]|].
        split; [eapply rw_cells_munchD; [exact AEFb| exact MUA| apply DWA; cbn; lia]|].
        split; [eapply rw_cells_munchD; [exact LC5| exact MU6| cbn; repeat split; try exact I; lia]|].
        exists rest. split; [exact LR5|]. eapply rw_cells_munchD; [exact EX5| exact MU6| szvm_g; cbn [disjoint_from]; repeat split; try exact I; lia]. }
      split; [eapply stdout_file_munchA; [exact SO| exact MUA| apply DWA; lia| apply DWA; lia]|].
      assert (PAYB : bytes_at psegs m (A + 6 + Lc) (map (Z_to_bv 8) payload)).
      { unfold payload, hdr_payload. rewrite <- skipn_map.
        replace (A + 6 + Lc) with (A + Z.of_nat (Z.to_nat (6 + Lc))) by lia.
        apply bytes_at_skipnT; [exact BA| rewrite length_map; unfold Prelim.zlength in *; lia]. }
      assert (KH : forall a, A <= a < A + cap -> eqon m m6 a).
      { intros a Ha. apply KEEP; [unfold id in BLK; clear - Ha BLK; lia|]. right; right; left.
        exists (HB p A cap). split; [exact INB'| cbn; lia]. }
      cbn [ac_buf ac_cfg ac_pay ac_lo ac_ab ac_sp d_prog d_cfg init_dstate fresh_dstate]. unfold ab3_addr, ab3_size, to_bytes.
      cbn [fst snd]. unfold A_TRF_SIZE.
      split; [eapply bytes_at_eqon; [exact PAYB| intros a Ha; apply KH; rewrite length_map in Ha;
                                      unfold Prelim.zlength in *; lia]|].
      split; [eapply bytes_at_eqon; [exact CFGB| intros a Ha; apply KH; rewrite length_map, CLEN in Ha; lia]|].
      split; [lia|]. split; [unfold Prelim.zlength; lia|]. split; [rewrite PLEN; unfold Prelim.zlength in *; lia|].
      split; [eapply rw_cells_munchD; [exact ERR| exact MUA| apply DWA; unfold RERRNO_A; cbn; lia]|].
      split.
      { destruct UP as [UPa UPb]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *.
        split; (eapply rw_cells_munchD; [eassumption| exact MUA| apply DWA; cbn; lia]). }
      split; [exact MI6|].
      split; [eapply stk_subT; [exact (STm _ WM06)| lia]|].
      split.
      { destruct AUX as (av & auxvs & auxr & rnd & AX1 & AB1 & AB2 & AT & BAv & R1 & BR & R2 & XS).
        exists av, auxvs, auxr, rnd. split; [| split; [| split]].
        - eapply rw_cells_munchD; [exact AX1| exact MUA| apply DWA; unfold RAUXV_CELL; cbn; lia].
        - eapply bytes_at_eqon; [exact AB1|]. intros a Ha.
          pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LU.
          rewrite LU in Ha.
          apply KEEP; [first [ (clear - Ha SAB AB47 AT BAv R1 BR R2; lia) | lia ]
                      | right; right; right; left; first [ (clear - Ha SAB AB47 AT BAv R1 BR R2; lia) | lia ]].
        - eapply bytes_at_eqon; [exact AB2|]. intros a Ha. cbn in Ha.
          apply KEEP; [first [ (clear - Ha SAB AB47 AT BAv R1 BR R2; lia) | lia ]
                      | right; right; right; left; first [ (clear - Ha SAB AB47 AT BAv R1 BR R2; lia) | lia ]].
        - repeat (split; [assumption|]). exact XS. }
      split.
      { eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MUA| exact WM06|]. intros x Hx. unfold A_hclearA.A_rt_pages in Hx.
        subst WA. cbn [outside].
        unfold id in FAK'. clear - Hx FAK' LY7 SX1 SX3 SX4 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia. }
      split.
      { (* Orig/, way (A): three pieces: below    's frame,    's frame and memcpy's window, target_run's own frame *)
        unfold stk_shz0, ARM_STACK_A in *.
        assert (Z1 : shz0 psegs m6 (S1 + 704 - (2^17)) ((2^17) - 704 - 4112)).
        { eapply shz0_munchA; [| exact MUA|].
          - exact (shz0_sub psegs m (SPE - (1024 + (2^17))) (1024 + (2^17)) (S1 + 704 - (2^17)) ((2^17) - 704 - 4112) ltac:(first [ (clear - TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ])
                     ltac:(first [ (clear - TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) SZS).
          - assert (NZ : shadow_of (S1 + 704 - (2^17)) + Z.of_nat (nshz (S1 + 704 - (2^17)) ((2^17) - 704 - 4112))
                         = shadow_of (S1 - 4112)
                         /\ shadow_of lo <= shadow_of (S1 + 704 - (2^17)))
              by (rewrite nshz_val by lia; rewrite !shadow_of_div; clear - TS S32 LO TL1 AL; unfold id in *;
                  Z.div_mod_to_equations; lia).
            subst WA. cbn [disjoint_from]. unfold id in FAK'.
            clear - NZ FAK' SX1 SX3 SX4 SX6 SPH SH2 SH3 SH8 TS LO TL1 AL LY8. unfold id in *. repeat split; try exact I; lia. }
        assert (Z2 : shz0 psegs m6 (S1 + 704 - (2^17) + ((2^17) - 704 - 4112)) 4112).
        { replace (S1 + 704 - (2^17) + ((2^17) - 704 - 4112)) with (S1 - (16 + 4096)) by lia.
          eapply shz0_munchA; [exact SZK5| exact MU6|]. replace (S1 - (16 + 4096)) with (S1 - 4112) by lia.
          rewrite SH7. cbn [disjoint_from]. clear - SH2 SH3 SH8 SX3 SX4 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia. }
        assert (Z3 : shz0 psegs m6 (S1 + 704 - (2^17) + ((2^17) - 704 - 4112 + 4112)) 704).
        { replace (S1 + 704 - (2^17) + ((2^17) - 704 - 4112 + 4112)) with S1 by lia.
          eapply shz0_munchA; [| exact MUA|].
          - exact (shz0_sub psegs m (SPE - (1024 + (2^17))) (1024 + (2^17)) S1 704 ltac:(first [ (clear - TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ])
                     ltac:(first [ (clear - TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) ltac:(first [ (clear - TS LO TL1 AL SAB AB47 RSP S32; unfold id in *; lia) | lia ]) SZS).
          - assert (NF' : shadow_of S1 + Z.of_nat (nshz S1 704) = shadow_of S1 + 88 /\ shadow_of S1 + 88 <= shadow_of SPE)
              by (rewrite nshz_val by lia; rewrite !shadow_of_div; clear - TS SP16 S32; unfold id in *; Z.div_mod_to_equations; lia).
            subst WA. cbn [disjoint_from]. unfold id in FAK'.
            clear - NF' FAK' SX2 SX3 SX4 SX6 SH2 SH3 SH8 SPH TS LO TL1 AL LY8. unfold id in *. repeat split; try exact I; lia. }
        pose proof (shz0_app psegs m6 (S1 + 704 - (2^17)) ((2^17) - 704 - 4112) 4112 ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(clear - S32; unfold id in *; Z.div_mod_to_equations; lia)
                      ltac:(clear - S32; unfold id in *; Z.div_mod_to_equations; lia) ltac:(lia) Z1 Z2) as Z12.
        pose proof (shz0_app psegs m6 (S1 + 704 - (2^17)) ((2^17) - 704 - 4112 + 4112) 704 ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(clear - S32; unfold id in *; Z.div_mod_to_equations; lia)
                      ltac:(clear - S32; unfold id in *; Z.div_mod_to_equations; lia) ltac:(lia) Z12 Z3) as Z123.
        replace ((2^17) - 704 - 4112 + 4112 + 704) with (2^17) in Z123 by lia. exact Z123. }
      split; [unfold stk_shw, shw in *; eapply wr_at_transport; [| exact WM06];
              exact (shw_sub psegs m (SPE - (1024 + (2^17))) (1024 + (2^17)) (S1 + 704 - ARM_STACK_A) ARM_STACK_A
                       ltac:(unfold ARM_STACK_A; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(unfold ARM_STACK_A; lia)
                       ltac:(unfold ARM_STACK_A; lia) ltac:(unfold ARM_STACK_A; lia) SWS)|].
      split.
      { apply (GS_FRAME m m6 GLOB). intros a (iv & IN & I1 & I2).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as X1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as X0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X1.
        apply (KIS a 1 (shadow_of a)); [lia| lia| lia|]. rewrite nshz_val by lia. replace (a + 1 - 1) with a by lia. lia. }
      split.
      { destruct GLOBS as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12).
        unfold glob_shzS, PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RERRNO_A, A_STDOUT_CONST in *.
        split; [eapply shz_eqonT; [exact G1| intros a Ha; eapply KIS; [| | | exact Ha]; lia| lia| lia]|].
        split; [eapply shz_eqonT; [exact G2| intros a Ha; eapply KIS; [| | | exact Ha]; lia| lia| lia]|].
        repeat (split; [eapply shz0_eqon; [eassumption| intros a Ha; eapply KIS; [| | | exact Ha]; lia]|]).
        eapply shz0_eqon; [eassumption| intros a Ha; eapply KIS; [| | | exact Ha]; lia]. }
      split; [unfold shw in *; eapply wr_at_transport; [exact SHWD| exact WM06]|].
      eapply ASpKitB.penvA_m_munchA; [exact PENV| exact MUA| exact WM06| | | | | |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe.
        (*      (           , recheck r49q: 2.466 s as one sentence): ashsafe's 14 conjuncts, one per sentence first;
           the repeat then finds nothing left, the same end state *)
        try (split; [apply DWA; lia|]). try (split; [apply DWA; lia|]). try (split; [apply DWA; lia|]).
        try (split; [apply DWA; lia|]). try (split; [apply DWA; lia|]). try (split; [apply DWA; lia|]).
        try (split; [apply DWA; lia|]). try (split; [apply DWA; lia|]). try (split; [apply DWA; lia|]).
        try (split; [apply DWA; lia|]). try (split; [apply DWA; lia|]). try (split; [apply DWA; lia|]).
        try (split; [apply DWA; lia|]).
        repeat (split; [apply DWA; lia|]). apply DWA; lia.
      - dwa_win DWA.
      - dwa_win DWA.
      - dwa_win DWA.
      - dwa_win DWA.
      - dwa_win DWA. }
    (* V's hull: its shadow writable, in the footprint *)
    unfold vhull_okA, vhullA_lo, vhullA_hi, VSIZE.
    assert (HL : 64 * ((Fr + 480) / 64) = Fr + 448 /\ 64 * ((Fr + 480 + 648 + 63) / 64) = Fr + 1152)
      by (clear - F64; Z.div_mod_to_equations; lia).
    destruct HL as [HL1 HL2]. rewrite HL1, HL2. split.
    - assert (WM26 : wmono psegs m2 m6)
        by (eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [exact WM3| exact WM4]| exact WM5]| exact WM6]).
      unfold shw in *. eapply wr_at_transport; [| exact WM26].
      exact (shw_sub psegs m2 Fr 2048 (Fr + 448) (Fr + 1152 - (Fr + 448)) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SWF).
    - rewrite !ESH.
      assert (SHH : shadow_of (Fr + 448) = shadow_of Fr + 56 /\ shadow_of (Fr + 1152) = shadow_of Fr + 144)
        by (rewrite !shadow_of_div; clear - F64; Z.div_mod_to_equations; lia).
      destruct SHH as [SHH1 SHH2]. rewrite SHH1, SHH2.
      eapply ExecF.rng_sub; [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia].
  Qed.

  Lemma frT_postA :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp t0 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (errv : word),
    forall (bitmap : Z),
    let LB' : list ABase.ablock := map to_ablock LB ++ LF in
    forall (HP : AHEAPa L RNG (psa_m st) LB' m),
    forall (INB : In (p, A, cap) LB),
    forall (LFB : forall b : ABase.ablock, In b LF -> ABase.ablk (ab_addr b) (ab_addr b + ab_size b)),
    forall (FAKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free L LB' 3),
    forall (SMF0 : FrameOccA.sm_free L LB' 0),
    forall (SMF3b : sm_free2A L LB' 3),
    forall (ATR : atraces_okA L),
    forall (BA : bytes_at psegs m A (map (Z_to_bv 8) content)),
    forall (FBC : Forall (fun c : Z => 0 <= c < 256) content),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (AEFa : rw_cells psegs m AddrA.d_tramp_armed [C1 (Z_to_bv 8 1)]),
    forall (AEFb : rw_cells psegs m (AddrA.d_tramp_armed + 4) [C4 (wz bitmap); C4 (wz 0)]),
    forall (ext : list byte),
    forall (LEXT : id (length ext = 4096%nat)),
    forall (IH0 : rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (SCI0 : rw_cells psegs m AddrA.d_sc_in [C8 (wz 0)]),
    forall (SCO0 : rw_cells psegs m AddrA.d_sc_out [C8 (wz 0)]),
    forall (SCD0 : rw_cells psegs m AddrA.d_sc_dict [C8 (wz 0)]),
    forall (SCW0 : rw_cells psegs m AddrA.d_sc_win [C8 (wz 0)]),
    forall (AUX : rauxv_okA m AB),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (UP : astdout_ptr_cells m),
    forall (FRM : frm0 fc),
    forall (SO : stdout_file m (psa_so st)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZS : stk_shz0 psegs m SPE TR_STACK_A),
    forall (SWS : stk_shw psegs m SPE TR_STACK_A),
    forall (GLOB : glob_shzA m),
    forall (GLOBS : glob_shzS m),
    forall (SHWD : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)),
    forall (PENV : PenvA.penvA_m m),
    forall (RLO : rng RNG lo (ABase.al_top L - lo)),
    forall (RSH : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)),
    forall (RFAKE : AFake_iface.afake_rng L RNG),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (RA2 : id (bv_unsigned ra <> ABase.AMALLOC_PC)),
    forall (RA3 : id (bv_unsigned ra <> ABase.AFREE_PC)),
    forall (CST : atr_cstop L sp s0),
    forall (UMAL : forall r : Z, In r A_TR_MALLOC_RAS -> In (ABase.AMALLOC_PC :: r :: atr_unw L sp ra) (ABase.al_U L)),
    forall (UFREE : In (ABase.AFREE_PC :: A_TR_FREE_RA :: atr_unw L sp ra) (ABase.al_U L)),
    forall (UM1 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U L)),
    forall (UM2 : In [ABase.AMALLOC_PC] (ABase.al_U L)),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 704 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 720 <= S1 <= SPE - 704),
    forall (S32' : S1 mod 16 = 0),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : AddrA.img_hi <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (INB' : In (HB p A cap) LB'),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : id (A mod 16 = 0)),
    forall (m1 : mem),
    forall (ws : list Z),
    forall (fsv top pad : list cell),
    forall (LW : length ws = 75%nat),
    forall (N43 : nth 43 ws 0 = A + 6 + Lc),
    forall (N44 : nth 44 ws 0 = zlength content - 6 - Lc),
    forall (N57 : nth 57 ws 0 = SHB),
    forall (FSZ : cells_size fsv = 104%nat),
    forall (TSZ : Z.of_nat (cells_size top) = SPE - (S1 + 704)),
    forall (EQP : fsv ++ top = pad ++ saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra),
    forall (FSV : rw_cells psegs m1 (S1 + 600) fsv),
    forall (TOPC : rw_cells psegs m1 (S1 + 704) top),
    forall (MU1 : munch [(SPE - 720, SPE)] m m1),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (2 ^ 17 + 1024)))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH3 : id (shadow_of (S1 - 4112) + 514 = shadow_of S1)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (2 ^ 17 + 1024)) <= shadow_of (S1 - 2 ^ 17))),
    forall (SH7 : Z.of_nat (nshz (S1 - 4112) 4112) = 514),
    forall (SH8 : id (shadow_of S1 + 88 <= shadow_of SPE)),
    forall (SH9 : id (shadow_of (S1 - 2 ^ 17) + 15872 = shadow_of (S1 - 4096))),
    forall (STm : forall m' : mem, wmono psegs m m' -> stk psegs m' lo SPE),
    forall (Fr : Z),
    forall (m2 : mem),
    forall (MU2 : munch [(ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + 11571200 / 8); (S1 - 4096, S1); (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FAB : ABase.ablk Fr (Fr + 2048)),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (SWF : shw psegs m2 Fr 2048),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + 11571200 / 8)),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= 17594333495296)),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of S1 <= Fr)),
    forall (RFK1 : rng RNG (ABase.al_fake L) 11571200),
    forall (RFK2 : rng RNG (shadow_of (ABase.al_fake L)) (11571200 / 8)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m3 : mem),
    forall (ws1 : list Z),
    forall (LW1 : length ws1 = 75%nat),
    forall (N70 : nth 70 ws1 0 = Fr),
    forall (N57b : nth 57 ws1 0 = SHB),
    forall (N43' : nth 43 ws1 0 = nth 43 ws 0),
    forall (N44' : nth 44 ws1 0 = nth 44 ws 0),
    forall (HDR3 : rw_cells psegs m3 Fr [C8 (wz A_TR_MAGIC); C8 (wz A_TR_DESC); C8 (wz A_TARGET_RUN); CB 2016 junk; C8 (wz (AFake_iface.fflag L 5 Fr))]),
    forall (SHA3 : rw_cells psegs m3 (shadow_of Fr) fksh_hd_cells),
    forall (SHL3 : rw_cells psegs m3 (shadow_of Fr + 4) fkloc_shcells),
    forall (SHR3 : rw_cells psegs m3 (shadow_of Fr + A_FKSH_TL) fksh_tl_cells),
    forall (VF3 : MemFill.filled m3 (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) (MemFill.ms_bb 0)),
    forall (MU3 : munch [(S1, S1 + 600); (Fr, Fr + 2048); (shadow_of Fr, shadow_of Fr + 256)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    let config : list Z := hdr_config Lc content in
    let payload : list Z := hdr_payload Lc content in
    forall (CLEN : length config = Z.to_nat Lc),
    forall (CFGB : bytes_at psegs m (A + 2) (map (Z_to_bv 8) config)),
    forall (BK' : id (AddrA.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    forall (BLK : id (A + cap <= ATOP /\ 0 <= cap /\ 0 <= Lc /\ 6 + Lc <= cap /\ AddrA.img_hi <= A /\ (A + cap <= Fr \/ Fr + 2048 <= A) /\ (A + cap <= 2147450880 \/ 17594333495296 <= A))),
    forall (BL5 : AddrA.img_hi <= A),
    forall (SCB : shadow_of (A + 2) + 1 <= lo),
    forall (m4 : mem),
    forall (ws2 : list Z),
    forall (LW2 : length ws2 = 75%nat),
    forall (N45 : nth 45 ws2 0 = t2_seedA Lc (map (Z_to_bv 8) config)),
    forall (N7b : nth 7 ws2 0 = Fr),
    forall (N41b : nth 41 ws2 0 = A + 2),
    forall (N5b : nth 5 ws2 0 = shadow_of Fr + 60),
    forall (N70b : nth 70 ws2 0 = nth 70 ws1 0),
    forall (N57c : nth 57 ws2 0 = SHB),
    forall (N43b : nth 43 ws2 0 = nth 43 ws1 0),
    forall (N44b : nth 44 ws2 0 = nth 44 ws1 0),
    forall (MU4 : munch [(S1, S1 + 600)] m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (LBK : forall b : ABase.ablock, In b LB' -> AddrA.img_hi <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP /\ (ab_addr b + ab_size b <= 2147450880 \/ 17594333495296 <= ab_addr b)),
    let R : Z -> Prop :=  fun a : Z => 0 <= a < AddrA.img_hi /\ ~ AddrA.d_tramp_ext <= a < AddrA.d_tramp_ext + 4096 /\ ~ AddrA.d_tramp_armed + 16 <= a < AddrA.d_tramp_armed + 24 /\ a <> AddrA.d_dsl_alloc_armed /\ a <> AddrA.d_fa_ready \/ 2147450880 <= a < 2147450880 + AddrA.img_hi / 8 \/ ABase.in_block LB' a \/ SPE <= a < 2 ^ 47 \/ (exists a' : Z, SPE <= a' < 2 ^ 47 /\ a = shadow_of a') \/ exists a' : Z, ABase.in_fake LB' a' /\ a = shadow_of a' in
    forall (IH8 : 8 * (AddrA.img_hi / 8) <= AddrA.img_hi < 8 * (AddrA.img_hi / 8) + 8),
    forall (SX1 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    forall (SX2 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of SPE)),
    forall (SX3 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of lo)),
    forall (SX4 : id (shadow_of lo <= shadow_of (S1 - 4112))),
    forall (SX5 : id (shadow_of Fr + 256 <= shadow_of SPE)),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of lo)),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    forall (KP04 : forall a : Z, 0 <= a < 2 ^ 64 -> R a -> eqon m m4 a),
    forall (WM04 : wmono psegs m m4),
    forall (HP4 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: LB') m4),
    let c0v : Z := t2_c0A Lc (map (Z_to_bv 8) config) in
    forall (CLEN' : Z.of_nat (length config) = Lc),
    forall (u3' u4' u5' u6' : word),
    forall (m5 : mem),
    forall (MU5 : munch [(S1 - (16 + 4096), S1); (shadow_of (S1 - (16 + 4096)), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24)] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (SZK5 : stk_shz0 psegs m5 S1 (16 + 4096)),
    forall (LC5 : rw_cells psegs m5 (AddrA.d_tramp_armed + 16) [C8 (wz (zlength (sched_ext config)))]),
    forall (rest : list byte),
    forall (LR5 : id (length rest = (4096 - length (sched_ext config))%nat)),
    forall (EX5 : rw_cells psegs m5 AddrA.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]),
    forall (W5 :  forall A' k : Z, 0 <= A' -> A' + k <= AddrA.img_hi -> 0 <= k -> ~ (A' < AddrA.d_tramp_ext + 4096 /\ AddrA.d_tramp_ext < A' + k) -> ~ (A' < AddrA.d_tramp_armed + 24 /\ AddrA.d_tramp_armed + 16 < A' + k) -> disjoint_from [(S1 - (16 + 4096), S1); (shadow_of (S1 - (16 + 4096)), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24)] A' k),
    forall (C0V : 0 <= c0v < 256),
    forall (m6 : mem),
    forall (x5 x6 x7 y1 y2 y3 y4 y5 y6 y7 : word),
    forall (FL6 : rw_cells psegs m6 S1 (aflo_cells Fr (t3_TA ws2 (A + 2) Lc c0v) (t3_XA ws2) ++ zcells [nth 71 ws2 0; nth 72 ws2 0; nth 73 ws2 0; nth 74 ws2 0])),
    forall (ARM6 : rw_cells psegs m6 AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 0)]),
    forall (FAR6 : rw_cells psegs m6 AddrA.d_fa_ready [C1 (Z_to_bv 8 1)]),
    forall (MU6 : munch [(S1, S1 + 568); (AddrA.d_dsl_alloc_armed, AddrA.d_dsl_alloc_armed + 1); (AddrA.d_fa_ready, AddrA.d_fa_ready + 1)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (MI6 : mem_inv psegs m6),
    exists (Ff : Z) (x1 x0 x2 x3 x11 x12 x13 x14 x15 x16 x17 x18 _ x28 x29 x30 x31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (T : atrsA), MS (mkR (wz A_TR_T2RA) (wz S1) gp (wz RATP_A) x5 x6 x7 (wz SPE) (wz S1) (wz 0) y1 y2 y3 y4 y5 y6 y7 (wz 32784) (wz 8208) (wz Lc) (wz 1) (wz SHB) (wz (shadow_of Fr)) (wz (Fr + 160)) (wz (Fr + 1056)) (wz (Fr + 480)) (wz (Fr + 672)) u3' u4' u5' u6') FR (wz A_tr_T3.A_TR_REP) fc None m6 (seg_rom psegs) = MS (hregsA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE 0 x1 x0 x2 x3 x11 x12 x13 x14 x15 x16 x17 x18 (wz 8208) (wz Lc) x28 x29 x30 x31) FR' (wz A_TR_REP) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RepHeadA AI glob_shzA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG (init_dstate (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) bitmap config payload) st m' /\ sprivXA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE T {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} m' /\ slots_invA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := payload; k_cfg := config; k_repeats := 1 + nth 0 config 0 mod 4; k_terse := Z.testbit (nth 0 config 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 config 0 / 8) mod 4)) |} T /\ flags_slotsA T false /\ spctx_okA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := payload; k_cfg := config; k_repeats := 1 + nth 0 config 0 mod 4; k_terse := Z.testbit (nth 0 config 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 config 0 / 8) mod 4)) |} SPE /\ fpA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG /\ unw_okA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} /\ FrameOccA.sm_free L LB' 3 /\ presFA AI {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} (winFA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE) m m'.
  Proof.
    intros L RNG ra sp gp t0 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t6 FR fc m st LB LF p A cap Lc content AB lo errv bitmap LB' HP INB LFB FAKB SMF3 SMF0 SMF3b ATR BA FBC CL CAP L0 L6 CAP8 EBM AEFa AEFb ext LEXT IH0 SCI0 SCO0 SCD0 SCW0 AUX SPE SAB AB47 TL1 LO SP0 ERR UP FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 SP16 ESP RSP SPA S1 S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP FSV TOPC MU1 D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH7 SH8 SH9 STm Fr m2 MU2 WM2 F0 F64 FAB FLO FHI SWF junk D8F D8K SF1 SF2 SF3 SF4 FSEP RFK1 RFK2 ESH m3 ws1 LW1 N70 N57b N43' N44' HDR3 SHA3 SHL3 SHR3 VF3 MU3 WM3 config payload CLEN CFGB BK' LCC DJF BLK BL5 SCB m4 ws2 LW2 N45 N7b N41b N5b N70b N57c N43b N44b MU4 WM4 LBK R IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 KP04 WM04 HP4 c0v CLEN' u3' u4' u5' u6' m5 MU5 WM5 SZK5 LC5 rest LR5 EX5 W5 C0V m6 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7 FL6 ARM6 FAR6 MU6 WM6 MI6. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    (* ---- the kept region through     and T3, the image but the four written cells, the frame's late parts ---- *)
    replace (S1 - (16 + 4096)) with (S1 - 4112) in MU5 by lia.
    assert (KP5 : forall a, 0 <= a < 2^64 -> R a -> eqon m4 m5 a).
    { intros a Ha HR. eapply eqon_munchT; [exact MU5| exact WM5| exact Ha|]. cbn [outside].
      destruct HR as [(I1 & I2 & I3 & _)|[I1|[(b & Hb & Hr)|[I1|[(a' & Ha' & ->)|(a' & (cls & FA & fn & Hin & Hr) & ->)]]]]].
      - clear - IH8 I1 I2 I3 SX3 SX4 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - clear - IH8 I1 SX3 SX4 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - pose proof (LBK b Hb) as X. clear - X Hr SX3 SX4 SPH SH8 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - clear - IH8 I1 SH8 SH2 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - assert (S' : 2147450880 <= shadow_of SPE <= shadow_of a' /\ shadow_of a' < 17594333495296)
          by (pose proof (div8_bounds a'); rewrite !shadow_of_div; unfold SHB; clear - Ha' D8E H RSP; unfold id in *;
              Z.div_mod_to_equations; lia).
        clear - S' SH8 SH2 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - pose proof (LBK _ Hin) as X. cbn in X.
        assert (S' : 2147450880 <= shadow_of a' /\ shadow_of a' + 1 <= shadow_of (S1 - 4112))
          by (pose proof (div8_bounds a'); rewrite !shadow_of_div; unfold SHB; clear - X Hr H TS LO TL1 AL S32; unfold id in *;
              Z.div_mod_to_equations; lia).
        clear - S' SH2 SH3 SH8 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia. }
    assert (KP6 : forall a, 0 <= a < 2^64 -> R a -> eqon m5 m6 a).
    { intros a Ha HR. eapply eqon_munchT; [exact MU6| exact WM6| exact Ha|]. cbn [outside].
      destruct HR as [(I1 & _ & _ & I4 & I5)|[I1|[(b & Hb & Hr)|[I1|[(a' & Ha' & ->)|(a' & (cls & FA & fn & Hin & Hr) & ->)]]]]].
      - clear - IH8 I1 I4 I5 TS LO TL1 AL. repeat split; try exact I; lia.
      - clear - IH8 I1 TS LO TL1 AL. repeat split; try exact I; lia.
      - pose proof (LBK b Hb) as X. clear - X Hr TS LO TL1 AL. repeat split; try exact I; lia.
      - clear - IH8 I1 TS LO TL1 AL. repeat split; try exact I; lia.
      - pose proof (div8_bounds a'). rewrite shadow_of_div. unfold SHB. clear - Ha' TS LO TL1 AL H. Z.div_mod_to_equations.
        repeat split; try exact I; lia.
      - pose proof (LBK _ Hin) as X. cbn in X. pose proof (div8_bounds a'). rewrite shadow_of_div. unfold SHB.
        clear - X Hr TS LO TL1 AL AH H. Z.div_mod_to_equations. repeat split; try exact I; lia. }
    assert (KEEP : forall a, 0 <= a < 2^64 -> R a -> eqon m m6 a)
      by (intros a Ha HR; eapply eqon_transT; [eapply eqon_transT; [exact (KP04 a Ha HR)| exact (KP5 a Ha HR)]| exact (KP6 a Ha HR)]).
    assert (KI : forall a, 0 <= a < AddrA.img_hi -> ~ (AddrA.d_tramp_ext <= a < AddrA.d_tramp_ext + 4096)
                 -> ~ (AddrA.d_tramp_armed + 16 <= a < AddrA.d_tramp_armed + 24) -> a <> AddrA.d_dsl_alloc_armed
                 -> a <> AddrA.d_fa_ready -> eqon m m6 a)
      by (intros a H1 H2 H3 H4 H5; apply KEEP; [lia| left; tauto]).
    (* the fake frame and its shadow, from T1 on *)
    assert (KF : forall a, (Fr <= a < Fr + 2048 \/ shadow_of Fr <= a < shadow_of Fr + 256) -> eqon m3 m6 a).
    { intros a Ha. assert (Ha' : 0 <= a < 2^64) by (clear - Ha F0 FHI LY8 AL AH SF1 SF2 SF3 SF4 TS LO TL1 RSP; unfold id in *; lia).
      eapply eqon_transT; [eapply eqon_transT|].
      - apply (eqon_munchT _ _ _ _ MU4 WM4 Ha'). cbn [outside]. clear - Ha FHI LY8 SF3 SF4 TS LO TL1 AL. unfold id in *.
        split; [lia| exact I].
      - apply (eqon_munchT _ _ _ _ MU5 WM5 Ha'). cbn [outside]. unfold id in FAB2.
        clear - Ha FHI LY8 SF1 SF2 SF3 SF4 SX3 SX4 SX6 SPH SH8 FAB2 TS LO TL1 AL FLO LY7. unfold id in *.
        repeat split; try exact I; lia.
      - apply (eqon_munchT _ _ _ _ MU6 WM6 Ha'). cbn [outside]. clear - Ha FHI LY8 SF1 SF2 SF3 SF4 TS LO TL1 AL FLO LY7.
        unfold id in *. repeat split; try exact I; lia. }
    (* Orig/: the real frame's parts T0 laid and nobody wrote again: its last 104 bytes and the bytes above it *)
    assert (KS : forall a, S1 + 600 <= a < SPE -> eqon m1 m6 a).
    { intros a Ha. assert (Ha' : 0 <= a < 2^64) by (clear - Ha TS RSP LO TL1 AL; lia).
      eapply eqon_transT; [eapply eqon_transT; [eapply eqon_transT; [eapply eqon_transT|]|]|].
      - apply (eqon_munchT _ _ _ _ MU2 WM2 Ha'). cbn [outside].
        clear - Ha LY8 SF4 SH2 SH4 SH8 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - apply (eqon_munchT _ _ _ _ MU3 WM3 Ha'). cbn [outside]. clear - Ha FHI LY8 SF3 SF4 TS LO TL1 AL. unfold id in *.
        repeat split; try exact I; lia.
      - apply (eqon_munchT _ _ _ _ MU4 WM4 Ha'). cbn [outside]. clear - Ha. split; [lia| exact I].
      - apply (eqon_munchT _ _ _ _ MU5 WM5 Ha'). cbn [outside]. clear - Ha SH2 SH3 SH8 TS LO TL1 AL. unfold id in *.
        repeat split; try exact I; lia.
      - apply (eqon_munchT _ _ _ _ MU6 WM6 Ha'). cbn [outside]. clear - Ha TS LO TL1 AL. repeat split; try exact I; lia. }
    assert (WM06 : wmono psegs m m6) by (eapply wmono_trans; [eapply wmono_trans; [exact WM04| exact WM5]| exact WM6]).
    (* every write of the prologue in one window: the stack from    's frame to SPE, the fake region and its shadow, the
       stack shadow below S1,    's two cells and the two flags (the heap blocks inside the fake region are FKK's) *)
    set (WA := [(S1 - 4112, SPE); (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L,
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 11571200);
                (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L),
                 shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L) + (11571200 / 8));
                (shadow_of (S1 - 4112), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096);
                (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24); (AddrA.d_dsl_alloc_armed, AddrA.d_dsl_alloc_armed + 1);
                (AddrA.d_fa_ready, AddrA.d_fa_ready + 1)]).
    assert (MUA : munch WA m m6).
    { assert (SUB : forall W, (forall x, outside WA x -> outside W x) -> sub_fp W WA) by (intros W H; exact H).
      eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans|]|]|]|].
      - eapply munch_weaken; [| exact MU1]. apply SUB. intros x Hx. subst WA. cbn [outside] in *. clear - Hx TS. lia.
      - eapply munch_weaken; [| exact MU2]. apply SUB. intros x Hx. subst WA. cbn [outside] in *.
        clear - Hx TS SH3 SH4. unfold id in *. repeat split; try exact I; lia.
      - eapply munch_weaken; [| exact MU3]. apply SUB. intros x Hx. subst WA. cbn [outside] in *.
        clear - Hx TS FLO FHI SF2 SF3. unfold id in *. repeat split; try exact I; lia.
      - eapply munch_weaken; [| exact MU4]. apply SUB. intros x Hx. subst WA. cbn [outside] in *. clear - Hx TS. lia.
      - eapply munch_weaken; [| exact MU5]. apply SUB. intros x Hx. subst WA. cbn [outside] in *. clear - Hx TS. lia.
      - eapply munch_weaken; [| exact MU6]. apply SUB. intros x Hx. subst WA. cbn [outside] in *. clear - Hx TS. lia. }
    (* the image (but the four cells) and its shadow are apart from WA *)
    assert (DWA : forall A' k, 0 <= A' -> 0 <= k -> A' + k <= 2147450880 + AddrA.img_hi / 8 ->
                  (A' + k <= AddrA.img_hi \/ 2147450880 <= A') ->
                  (A' + k <= AddrA.d_tramp_ext \/ AddrA.d_tramp_ext + 4096 <= A') ->
                  (A' + k <= AddrA.d_tramp_armed + 16 \/ AddrA.d_tramp_armed + 24 <= A') ->
                  (A' + k <= AddrA.d_dsl_alloc_armed \/ AddrA.d_dsl_alloc_armed + 1 <= A') ->
                  (A' + k <= AddrA.d_fa_ready \/ AddrA.d_fa_ready + 1 <= A') -> disjoint_from WA A' k).
    { intros A' k K0 K1 K2 K3 K4 K5 K6 K7. subst WA. cbn [disjoint_from]. unfold id in FAK'.
      clear - IH8 K0 K1 K2 K3 K4 K5 K6 K7 FAK' LY7 SX1 SX3 SX4 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia. }
    (* the heap through     and T3, with the fresh frame last *)
    assert (HP5 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: LB') m5).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP4| exact MU5| exact WM5|].
      destruct ACI_DSLC as (iv & IN & I1 & I2).
      constructor; [| constructor; [| constructor; [| constructor; [| constructor]]]]; cbn [fst snd];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      - left; left; split; lia.
      - right; right; left. rewrite !shadow_of_div. unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
        clear - S32 TS LO TL1 AL SAB AB47. unfold id in *. Z.div_mod_to_equations. split; lia.
      - left; right; left. exists iv. split; [exact IN| unfold A_DSLC_LO, A_DSLC_HI in *; lia].
      - left; right; left. exists iv. split; [exact IN| unfold A_DSLC_LO, A_DSLC_HI in *; lia]. }
    assert (HP6 : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ (LF ++ [FKBo A_TR_FKC Fr])) m6).
    { assert (HP6' : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: LB') m6).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP5| exact MU6| exact WM6|].
        destruct ACI_DSLC as (iv & IN & I1 & I2).
        constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
        - left; left; split; lia.
        - left; right; left. exists iv. split; [exact IN| unfold A_DSLC_LO, A_DSLC_HI in *; lia].
        - left; right; left. exists iv. split; [exact IN| unfold A_DSLC_LO, A_DSLC_HI in *; lia]. }
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HP6'].
      subst LB'. rewrite app_assoc. apply Permutation_cons_append. }
    (* the fake frame's cells at m6, in the summary's cuts *)
    assert (HDR6 : rw_cells psegs m6 Fr [C8 (wz A_TR_MAGIC); C8 (wz A_TR_DESC); C8 (wz A_TARGET_RUN); CB 2016 junk;
                                         C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 5 Fr))])
      by (eapply rw_cells_eqon; [exact HDR3| intros a Ha; apply KF; left; szvm Ha; lia]).
    (*      (           ): the 2016 bytes cut by Tac.rw_cells_split_CB (no unary length / size side goals) *)
    change [C8 (wz A_TR_MAGIC); C8 (wz A_TR_DESC); C8 (wz A_TARGET_RUN); CB 2016 junk;
            C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 5 Fr))]
      with ([C8 (wz A_TR_MAGIC); C8 (wz A_TR_DESC); C8 (wz A_TARGET_RUN)] ++ CB 2016 junk
            :: [C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 5 Fr))]) in HDR6.
    apply (rw_cells_split_CB psegs _ _ _ _ _ _ [8; 448; 648; 136; 240; 536]%nat) in HDR6; [| vm_compute; reflexivity].
    cbn [app mk_CB_cells] in HDR6.
    (* ---- the post at the repeat head ---- *)
    assert (FBCF : Forall (fun b : Z => 0 <= b < 256) config) by (unfold config, hdr_config; apply Forall_firstn', Forall_skipn'; exact FBC).
    assert (FBP : Forall (fun b : Z => 0 <= b < 256) payload) by (unfold payload, hdr_payload; apply Forall_skipn'; exact FBC).
    assert (PLEN : zlength payload = zlength content - 6 - Lc)
      by (unfold payload, hdr_payload, Prelim.zlength; rewrite length_skipn; clear - L0 L6; unfold Prelim.zlength in *; lia).
    assert (C0E : c0v = nth 0 config 0).
    { subst c0v. unfold t2_c0A. destruct (Z.eqb_spec Lc 0) as [E0|E0].
      - rewrite nth_overflow by lia. reflexivity.
      - rewrite (zbyte_at_to_bytesA config 0 FBCF ltac:(lia)). reflexivity. }
    assert (C0R : 0 <= nth 0 config 0 < 256) by (rewrite <- C0E; exact C0V).
    destruct (c0_fieldsT _ C0R) as (CB1 & CB2 & CB3).
    assert (SVF : shadow_of (Fr + 480) = shadow_of Fr + 60) by (rewrite !shadow_of_div; clear - F64; Z.div_mod_to_equations; lia).
    assert (NVF : Z.of_nat (nshz (Fr + 480) 648) = 81) by (rewrite nshz_val by lia; clear - F64; Z.div_mod_to_equations; lia).
    (* r2 hregsA: ra x1, t0-t2 x5-x7, a1-a7 x11-x17, s2 x18 (0x8010), s3 x19 (the statement's 8208), s4 x20 (Lc),
       t3-t6 x28-x31 (   's return values, kept by T3) *)
    exists Fr, (wz A_TR_T2RA), x5, x6, x7, y1, y2, y3, y4, y5, y6, y7, (wz 0x8010), (wz 0x2010), u3', u4', u5', u6', FR, fc, m6,
      (t3_TA ws2 (A + 2) Lc c0v).
    split.
    { unfold hregsA, lregsA, V_A, A_V_OFF. cbn [ac_sp ac_s1 ac_fr ac_gp].
      rewrite (MState.Z_to_bv_bv_unsigned gp).
      replace (Fr + 480 + 576) with (Fr + 1056) by lia. replace (Fr + 480 + 192) with (Fr + 672) by lia. reflexivity. }
    split; [exact FRM|].
    split.
    { (* RepHeadA *)
      exact (frT_repheadA L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m st LB LF p A cap Lc content AB lo errv bitmap BA CL CAP L0 L6 CAP8 EBM AEFa AEFb ext LEXT IH0 SCI0 SCO0 SCD0 SCW0 AUX SAB AB47 TL1 LO SP0 ERR UP SO RTC SZS SWS GLOB GLOBS SHWD PENV RA1 SP16 ESP RSP SPA S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH7 SH8 SH9 STm Fr m2 F0 F64 FLO FHI SWF junk D8F D8K SF1 SF2 SF3 SF4 FSEP RFK2 ESH m3 ws1 LW1 N70 N57b N43' N44' VF3 WM3 CLEN CFGB BK' LCC DJF BLK BL5 SCB m4 ws2 LW2 N45 N7b N41b N5b N70b N57c N43b N44b WM4 IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 CLEN' m5 WM5 SZK5 LC5 rest LR5 EX5 W5 C0V m6 ARM6 FAR6 MU6 WM6 MI6 KEEP KF WM06 MUA DWA HP6 HDR6 PLEN C0E C0R CB1 CB2 CB3 SVF NVF). }
    split.
    { (* sprivXA (Orig/): the contract's frame from T3's cells and T0's last 104 bytes; the rest of the spine's
         cells; the arms' locals in the fake frame *)
      exact (frT_sprivA L ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m LB LF p A cap Lc content AB lo bitmap CL CAP L0 L6 CAP8 EBM ext LEXT SAB AB47 TL1 LO SP0 SZS SWS RA1 SP16 ESP RSP SPA S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM m1 ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP FSV TOPC D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH8 SH9 STm Fr F0 F64 FLO FHI junk D8F D8K SF1 SF2 SF3 SF4 FSEP ESH m3 ws1 LW1 N70 N57b N43' N44' SHA3 SHL3 SHR3 CLEN BK' LCC DJF BLK BL5 SCB ws2 LW2 N45 N7b N41b N5b N70b N57c N43b N44b IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 CLEN' rest LR5 W5 C0V m6 FL6 KF KS WM06 MUA DWA HDR6 PLEN C0E C0R CB1 CB2 CB3 SVF). }
    split.
    { (* slots_invA (Orig/): over the run's words T3 read out of the frame *)
      unfold slots_invA, t3_TA.
      cbn [at_cfg at_pay at_pay_len at_cfg_len at_repeats at_c03 at_terse at_step_max at_seed
           ac_cfg ac_pay k_prog k_cfg k_repeats k_terse k_step_max].
      rewrite C0E.
      split; [reflexivity|]. split; [rewrite N43b, N43', N43; reflexivity|].
      split; [rewrite N44b, N44', N44; symmetry; exact PLEN|].
      split; [unfold Prelim.zlength; lia|].
      split; [rewrite CB1; lia|]. split; [rewrite CB1; lia|]. split; [exact CB2|].
      split; [rewrite <- CB3, land_6_63T; reflexivity|].
      rewrite N45. unfold t2_seedA, seed_of, A_RNG_XOR. destruct (Z.ltb_spec Lc 2) as [L2|L2].
      + rewrite (nth_overflow config) by lia. rewrite Z.lxor_0_r. reflexivity.
      + rewrite (zbyte_at_to_bytesA config 1 FBCF ltac:(lia)). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth. cbn [Z.to_nat Pos.to_nat].
        assert (B1 : 0 <= nth 1 config 0 < 256) by (exact (proj1 (Forall_forall _ _) FBCF _ (@nth_In Z 1%nat config 0 ltac:(lia)))).
        rewrite Z.lxor_comm. destruct (Z.eqb_spec (Z.lxor 11400714819323198485 (nth 1 config 0)) 0) as [E0|NE]; [| reflexivity].
        exfalso. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0. lia. }
    split; [split; reflexivity|].
    split.
    { (* spctx_okA *)
      unfold spctx_okA, actx_okA, V_A, A_V_OFF, A_V_SIZE.
      cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L k_prog k_cfg k_repeats k_terse k_step_max].
      unfold ab3_addr, ab3_size. cbn [fst snd]. unfold A_TRF_SIZE.
      pose proof FAB as FABu. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FABu.
      split.
      { split; [clear - S32; unfold id in *; Z.div_mod_to_equations; lia|]. split; [exact TL1|]. split; [unfold ARM_STACK_A; lia|]. split; [lia|]. split; [exact AB47|].
        split; [clear - F64; Z.div_mod_to_equations; lia|]. split; [exact INB|]. split; [lia|]. split; [exact FAKB|].
        split; [intros b Hb; apply in_app_or in Hb as [Hb|[<-|[]]];
                [exact (LFB b Hb)| cbn; change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048; exact FAB]|].
        split; [exists A_TR_FKC; split; [apply in_or_app; right; left; reflexivity| change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048; lia]|].
        split; [exact (sm_free_subT L (map to_ablock LB) LF 3 A_TR_FKC Fr ltac:(unfold A_TR_FKC; lia) SMF3)|].
        split; [exact UM1|]. split; [exact UM2|].
        split; [unfold amem_rng, SHB, HIGHMEM_LO; clear - FABu AH; lia|]. split; [lia|]. split; [lia|].
        split; [exact (sm_free_subT L (map to_ablock LB) LF 0 A_TR_FKC Fr ltac:(unfold A_TR_FKC; lia) SMF0)|].
        split; [exact (sm_free2_subT L (map to_ablock LB) LF 3 A_TR_FKC Fr ltac:(unfold A_TR_FKC; lia) SMF3b)| exact ATR]. }
      split; [apply in_or_app; right; left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact SP16|].
      split; [unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A; lia|]. split; [exact SP0|]. split; [exact SAB|]. split; [lia|].
      split; [unfold Prelim.zlength; lia|]. split; [rewrite PLEN; unfold Prelim.zlength in *; lia|]. split; [exact CAP|].
      split; [unfold id in CAP8; exact CAP8|]. split; [exact FBP|]. split; [exact FBCF|].
      split; [pose proof (Z.mod_pos_bound (nth 0 config 0) 4 ltac:(lia)); lia|].
      assert (Q : (nth 0 config 0 / 8) mod 4 = 0 \/ (nth 0 config 0 / 8) mod 4 = 1 \/ (nth 0 config 0 / 8) mod 4 = 2
                  \/ (nth 0 config 0 / 8) mod 4 = 3) by (pose proof (Z.mod_pos_bound (nth 0 config 0 / 8) 4 ltac:(lia)); lia).
      destruct Q as [E|[E|[E|E]]]; rewrite E; [left| right; left| right; right; left| right; right; right]; reflexivity. }
    split.
    { (* fpA *)
      unfold fpA, V_A, A_V_OFF, A_V_SIZE. cbn [ac_lo ac_L ac_fr].
      split; [exact RLO|]. split; [exact RSH|]. split; [exact RIMG|]. split; [exact RIMGS|]. split; [exact RFAKE|].
      split; [eapply ExecF.rng_sub; [exact RFK1| lia| lia]|].
      split; [rewrite NVF, SVF; eapply ExecF.rng_sub; [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia]|].
      split; [eapply ExecF.rng_sub; [exact RFK1| lia| lia]|].
      eapply ExecF.rng_sub; [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia]. }
    split.
    { (* unw_okA *)
      unfold unw_okA. cbn [sv1 sv8 ac_L]. rewrite <- ESP. unfold id in RA2, RA3.
      split; [exact RA1|]. split; [exact RA2|]. split; [exact RA3|]. split; [exact CST|]. split; [exact UMAL| exact UFREE]. }
    split; [exact SMF3|].
    (* presFA: every client address of the context is in the kept region, or a heap block's pinned shadow *)
    exact (frT_presA L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m st LB LF p A cap Lc content AB lo bitmap HP CL CAP L0 L6 CAP8 EBM ext LEXT SAB AB47 TL1 LO SP0 RA1 SP16 ESP RSP SPA S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB KQ B0 BT BM ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH8 SH9 Fr F0 F64 FLO FHI D8F D8K SF1 SF2 SF3 SF4 FSEP ESH ws1 LW1 N70 N57b N43' N44' CLEN BK' LCC DJF BLK BL5 SCB ws2 LW2 N45 N7b N41b N5b N70b N57c N43b N44b IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 CLEN' rest LR5 W5 C0V m6 KEEP DWA HP6 PLEN C0E C0R CB1 CB2 CB3 SVF).
  Qed.

  Lemma frT_midA :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (errv : word),
    forall (bitmap : Z),
    let LB' : list ABase.ablock := map to_ablock LB ++ LF in
    forall (HP : AHEAPa L RNG (psa_m st) LB' m),
    forall (INB : In (p, A, cap) LB),
    forall (LFB : forall b : ABase.ablock, In b LF -> ABase.ablk (ab_addr b) (ab_addr b + ab_size b)),
    forall (FAKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free L LB' 3),
    forall (SMF0 : FrameOccA.sm_free L LB' 0),
    forall (SMF3b : sm_free2A L LB' 3),
    forall (ATR : atraces_okA L),
    forall (BA : bytes_at psegs m A (map (Z_to_bv 8) content)),
    forall (FBC : Forall (fun c : Z => 0 <= c < 256) content),
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (AEFa : rw_cells psegs m AddrA.d_tramp_armed [C1 (Z_to_bv 8 1)]),
    forall (AEFb : rw_cells psegs m (AddrA.d_tramp_armed + 4) [C4 (wz bitmap); C4 (wz 0)]),
    forall (ext : list byte),
    forall (LEXT : id (length ext = 4096%nat)),
    forall (DSLC : dslc_cells0A m),
    forall (AUX : rauxv_okA m AB),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (UP : astdout_ptr_cells m),
    forall (FRM : frm0 fc),
    forall (SO : stdout_file m (psa_so st)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZS : stk_shz0 psegs m SPE TR_STACK_A),
    forall (SWS : stk_shw psegs m SPE TR_STACK_A),
    forall (GLOB : glob_shzA m),
    forall (GLOBS : glob_shzS m),
    forall (SHWD : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)),
    forall (PENV : PenvA.penvA_m m),
    forall (RLO : rng RNG lo (ABase.al_top L - lo)),
    forall (RSH : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RLOS : rng RNG lo (SPE - lo)),
    forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)),
    forall (RFAKE : AFake_iface.afake_rng L RNG),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (RA2 : id (bv_unsigned ra <> ABase.AMALLOC_PC)),
    forall (RA3 : id (bv_unsigned ra <> ABase.AFREE_PC)),
    forall (CST : atr_cstop L sp s0),
    forall (UMAL : forall r : Z, In r A_TR_MALLOC_RAS -> In (ABase.AMALLOC_PC :: r :: atr_unw L sp ra) (ABase.al_U L)),
    forall (UFREE : In (ABase.AFREE_PC :: A_TR_FREE_RA :: atr_unw L sp ra) (ABase.al_U L)),
    forall (UM1 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U L)),
    forall (UM2 : In [ABase.AMALLOC_PC] (ABase.al_U L)),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 704 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 720 <= S1 <= SPE - 704),
    forall (S32' : S1 mod 16 = 0),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : AddrA.img_hi <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (INB' : In (HB p A cap) LB'),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : id (A mod 16 = 0)),
    forall (m1 : mem),
    forall (ws : list Z),
    forall (fsv top pad : list cell),
    forall (LW : length ws = 75%nat),
    forall (N43 : nth 43 ws 0 = A + 6 + Lc),
    forall (N44 : nth 44 ws 0 = zlength content - 6 - Lc),
    forall (N57 : nth 57 ws 0 = SHB),
    forall (FSZ : cells_size fsv = 104%nat),
    forall (TSZ : Z.of_nat (cells_size top) = SPE - (S1 + 704)),
    forall (EQP : fsv ++ top = pad ++ saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra),
    forall (FSV : rw_cells psegs m1 (S1 + 600) fsv),
    forall (TOPC : rw_cells psegs m1 (S1 + 704) top),
    forall (MU1 : munch [(SPE - 720, SPE)] m m1),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (2 ^ 17 + 1024)))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH3 : id (shadow_of (S1 - 4112) + 514 = shadow_of S1)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (2 ^ 17 + 1024)) <= shadow_of (S1 - 2 ^ 17))),
    forall (SH7 : Z.of_nat (nshz (S1 - 4112) 4112) = 514),
    forall (SH8 : id (shadow_of S1 + 88 <= shadow_of SPE)),
    forall (SH9 : id (shadow_of (S1 - 2 ^ 17) + 15872 = shadow_of (S1 - 4096))),
    forall (STm : forall m' : mem, wmono psegs m m' -> stk psegs m' lo SPE),
    forall (Fr : Z),
    forall (m2 : mem),
    forall (MU2 : munch [(ABase.al_fake L, ABase.al_fake L + 11571200); (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + 11571200 / 8); (S1 - 4096, S1); (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + 512)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FAB : ABase.ablk Fr (Fr + 2048)),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (SWF : shw psegs m2 Fr 2048),
    forall (junk : list byte),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + 11571200 / 8)),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= 17594333495296)),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of S1 <= Fr)),
    forall (RFK1 : rng RNG (ABase.al_fake L) 11571200),
    forall (RFK2 : rng RNG (shadow_of (ABase.al_fake L)) (11571200 / 8)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (m3 : mem),
    forall (ws1 : list Z),
    forall (LW1 : length ws1 = 75%nat),
    forall (N70 : nth 70 ws1 0 = Fr),
    forall (N57b : nth 57 ws1 0 = SHB),
    forall (N43' : nth 43 ws1 0 = nth 43 ws 0),
    forall (N44' : nth 44 ws1 0 = nth 44 ws 0),
    forall (HDR3 : rw_cells psegs m3 Fr [C8 (wz A_TR_MAGIC); C8 (wz A_TR_DESC); C8 (wz A_TARGET_RUN); CB 2016 junk; C8 (wz (AFake_iface.fflag L 5 Fr))]),
    forall (SHA3 : rw_cells psegs m3 (shadow_of Fr) fksh_hd_cells),
    forall (SHL3 : rw_cells psegs m3 (shadow_of Fr + 4) fkloc_shcells),
    forall (SHR3 : rw_cells psegs m3 (shadow_of Fr + A_FKSH_TL) fksh_tl_cells),
    forall (VF3 : MemFill.filled m3 (shadow_of Fr + 60) (shadow_of Fr + 60 + 81) (MemFill.ms_bb 0)),
    forall (MU3 : munch [(S1, S1 + 600); (Fr, Fr + 2048); (shadow_of Fr, shadow_of Fr + 256)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    let config : list Z := hdr_config Lc content in
    let payload : list Z := hdr_payload Lc content in
    forall (CLEN : length config = Z.to_nat Lc),
    forall (CFGB : bytes_at psegs m (A + 2) (map (Z_to_bv 8) config)),
    forall (BK' : id (AddrA.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    forall (BLK : id (A + cap <= ATOP /\ 0 <= cap /\ 0 <= Lc /\ 6 + Lc <= cap /\ AddrA.img_hi <= A /\ (A + cap <= Fr \/ Fr + 2048 <= A) /\ (A + cap <= 2147450880 \/ 17594333495296 <= A))),
    forall (BL5 : AddrA.img_hi <= A),
    forall (SCB : shadow_of (A + 2) + 1 <= lo),
    forall (m4 : mem),
    forall (ws2 : list Z),
    forall (LW2 : length ws2 = 75%nat),
    forall (N45 : nth 45 ws2 0 = t2_seedA Lc (map (Z_to_bv 8) config)),
    forall (N7b : nth 7 ws2 0 = Fr),
    forall (N41b : nth 41 ws2 0 = A + 2),
    forall (N5b : nth 5 ws2 0 = shadow_of Fr + 60),
    forall (N70b : nth 70 ws2 0 = nth 70 ws1 0),
    forall (N57c : nth 57 ws2 0 = SHB),
    forall (N43b : nth 43 ws2 0 = nth 43 ws1 0),
    forall (N44b : nth 44 ws2 0 = nth 44 ws1 0),
    forall (FWS4 : rw_cells psegs m4 S1 (zcells ws2)),
    forall (MU4 : munch [(S1, S1 + 600)] m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (LBK : forall b : ABase.ablock, In b LB' -> AddrA.img_hi <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP /\ (ab_addr b + ab_size b <= 2147450880 \/ 17594333495296 <= ab_addr b)),
    let R : Z -> Prop :=  fun a : Z => 0 <= a < AddrA.img_hi /\ ~ AddrA.d_tramp_ext <= a < AddrA.d_tramp_ext + 4096 /\ ~ AddrA.d_tramp_armed + 16 <= a < AddrA.d_tramp_armed + 24 /\ a <> AddrA.d_dsl_alloc_armed /\ a <> AddrA.d_fa_ready \/ 2147450880 <= a < 2147450880 + AddrA.img_hi / 8 \/ ABase.in_block LB' a \/ SPE <= a < 2 ^ 47 \/ (exists a' : Z, SPE <= a' < 2 ^ 47 /\ a = shadow_of a') \/ exists a' : Z, ABase.in_fake LB' a' /\ a = shadow_of a' in
    forall (IH8 : 8 * (AddrA.img_hi / 8) <= AddrA.img_hi < 8 * (AddrA.img_hi / 8) + 8),
    forall (SX1 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    forall (SX2 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of SPE)),
    forall (SX3 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of lo)),
    forall (SX4 : id (shadow_of lo <= shadow_of (S1 - 4112))),
    forall (SX5 : id (shadow_of Fr + 256 <= shadow_of SPE)),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of lo)),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    forall (KP04 : forall a : Z, 0 <= a < 2 ^ 64 -> R a -> eqon m m4 a),
    forall (KI04 : forall a : Z, 0 <= a < AddrA.img_hi -> eqon m m4 a),
    forall (WM04 : wmono psegs m m4),
    forall (HP4 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: LB') m4),
    let c0v : Z := t2_c0A Lc (map (Z_to_bv 8) config) in
    forall (CLEN' : Z.of_nat (length config) = Lc),
    forall (w0' u1' u2' b0' b1' b2' b3' b4' b5' b6' b7' u3' u4' u5' u6' : word),
    forall (m5 : mem),
    forall (MU5 : munch [(S1 - (16 + 4096), S1); (shadow_of (S1 - (16 + 4096)), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24)] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (MI5 : mem_inv psegs m5),
    forall (SZK5 : stk_shz0 psegs m5 S1 (16 + 4096)),
    forall (LC5 : rw_cells psegs m5 (AddrA.d_tramp_armed + 16) [C8 (wz (zlength (sched_ext config)))]),
    forall (rest : list byte),
    forall (LR5 : id (length rest = (4096 - length (sched_ext config))%nat)),
    forall (EX5 : rw_cells psegs m5 AddrA.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]),
    ExecF.evtF psegs RNG (fun ms' : machine_state => exists (Ff : Z) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 _ x28 x29 x30 x31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (T : atrsA), ms' = MS (hregsA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE 0 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 (wz 8208) (wz Lc) x28 x29 x30 x31) FR' (wz A_TR_REP) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RepHeadA AI glob_shzA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG (init_dstate (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) bitmap config payload) st m' /\ sprivXA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE T {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} m' /\ slots_invA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := payload; k_cfg := config; k_repeats := 1 + nth 0 config 0 mod 4; k_terse := Z.testbit (nth 0 config 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 config 0 / 8) mod 4)) |} T /\ flags_slotsA T false /\ spctx_okA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} {| k_prog := payload; k_cfg := config; k_repeats := 1 + nth 0 config 0 mod 4; k_terse := Z.testbit (nth 0 config 0) 2; k_step_max := 1024 ≪ (2 * ((nth 0 config 0 / 8) mod 4)) |} SPE /\ fpA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} RNG /\ unw_okA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} /\ FrameOccA.sm_free L LB' 3 /\ presFA AI {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} (winFA {| ac_sp := S1 + A_TRF_SIZE; ac_s1 := S1; ac_fr := Ff; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_fk := LF ++ [FKBo A_TR_FKC Ff]; ac_pay := A + 6 + Lc; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_L := L |} SPE) m m') (MS (mkR (wz A_TR_T2RA) (wz S1) gp (wz RATP_A) w0' u1' u2' (wz SPE) (wz S1) b0' b1' b2' b3' b4' b5' b6' b7' (wz (c0v ≫ 2)) (wz c0v) (wz Lc) (wz Fr) (wz (A + 2)) (wz (shadow_of Fr)) (wz SHB) (wz Fr) (wz (shadow_of Fr + 60)) s11 u3' u4' u5' u6') FR (wz A_TR_T2RA) fc None m5 (seg_rom psegs)).
  Proof.
    intros L RNG ra sp gp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t6 FR fc m st LB LF p A cap Lc content AB lo errv bitmap LB' HP INB LFB FAKB SMF3 SMF0 SMF3b ATR BA FBC CL CAP L0 L6 CAP8 EBM AEFa AEFb ext LEXT DSLC AUX SPE SAB AB47 TL1 LO SP0 ERR UP FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RLOS RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 SP16 ESP RSP SPA S1 S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP FSV TOPC MU1 D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH7 SH8 SH9 STm Fr m2 MU2 WM2 F0 F64 FAB FLO FHI SWF junk D8F D8K SF1 SF2 SF3 SF4 FSEP RFK1 RFK2 ESH m3 ws1 LW1 N70 N57b N43' N44' HDR3 SHA3 SHL3 SHR3 VF3 MU3 WM3 config payload CLEN CFGB BK' LCC DJF BLK BL5 SCB m4 ws2 LW2 N45 N7b N41b N5b N70b N57c N43b N44b FWS4 MU4 WM4 LBK R IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 KP04 KI04 WM04 HP4 c0v CLEN' w0' u1' u2' b0' b1' b2' b3' b4' b5' b6' b7' u3' u4' u5' u6' m5 MU5 WM5 MI5 SZK5 LC5 rest LR5 EX5. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    (* ---- T3: the armed flag, the run-constant slots, to the repeat head ---- *)
    destruct DSLC as (ARM0 & FAR0 & IH0 & SCI0 & SCO0 & SCD0 & SCW0).
    assert (W5 : forall A' k, 0 <= A' -> A' + k <= AddrA.img_hi -> 0 <= k ->
               ~ (A' < AddrA.d_tramp_ext + 4096 /\ AddrA.d_tramp_ext < A' + k) ->
               ~ (A' < AddrA.d_tramp_armed + 24 /\ AddrA.d_tramp_armed + 16 < A' + k) ->
               disjoint_from [(S1 - (16 + 4096), S1); (shadow_of (S1 - (16 + 4096)), shadow_of S1);
                              (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24)] A' k).
    { intros A' k K0 K1 K2 N1 N2. cbn [disjoint_from]. replace (S1 - (16 + 4096)) with (S1 - 4112) by lia.
      clear - K0 K1 K2 N1 N2 SX3 SX4 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia. }
    assert (ARM5 : rw_cells psegs m5 AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)]).
    { eapply rw_cells_munchD; [eapply rw_cells_eqon; [exact ARM0| intros a Ha; apply KI04; cbn in Ha; lia]| exact MU5|].
      apply W5; cbn; lia. }
    assert (FAR5 : rw_cells psegs m5 AddrA.d_fa_ready [C1 (Z_to_bv 8 0)]).
    { eapply rw_cells_munchD; [eapply rw_cells_eqon; [exact FAR0| intros a Ha; apply KI04; cbn in Ha; lia]| exact MU5|].
      apply W5; cbn; lia. }
    assert (FWS5 : rw_cells psegs m5 S1 (zcells ws2)).
    { eapply rw_cells_munchD; [exact FWS4| exact MU5|]. rewrite zcells_size, LW2. change (Z.of_nat (8 * 75)) with 600.
      cbn [disjoint_from].
      replace (S1 - (16 + 4096)) with (S1 - 4112) by lia. clear - SH2 SH3 SH8 TS LO TL1 AL. unfold id in *.
      repeat split; try exact I; lia. }
    assert (C0V : 0 <= c0v < 256)
      by (subst c0v; unfold t2_c0A; destruct (Lc =? 0); [lia| apply zbyte_at_range]).
    (*      (           ): one sentence per premise; the continuation stays *)
    eapply (A_tr_T3 RNG _ S1 Fr (A + 2) Lc c0v ws2 m5 FR fc (Z_to_bv 8 0)).
    1: lia.
    1: lia.
    1: exact C0V.
    1: lia.
    1: lia.
    1: lia.
    1: exact LW2.
    1: exact FWS5.
    1: exact N5b.
    1: exact N7b.
    1: rewrite N70b; exact N70.
    1: exact N41b.
    1: exact N57c.
    1: exact ARM5.
    1: exact FAR5.
    1: exact MI5.
    1: exact RIMG.
    1: eapply ExecF.rng_sub; [exact RLOS| lia| lia].
    (* r2 T3: ten free words (t0 t1 t2 a1 .. a7) *)
    intros m6 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7 FL6 ARM6 FAR6 MU6 WM6 MI6.
    apply ExecF.evtF_done.
    exact (frT_postA L RNG ra sp gp t0 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t6 FR fc m st LB LF p A cap Lc content AB lo errv bitmap HP INB LFB FAKB SMF3 SMF0 SMF3b ATR BA FBC CL CAP L0 L6 CAP8 EBM AEFa AEFb ext LEXT IH0 SCI0 SCO0 SCD0 SCW0 AUX SAB AB47 TL1 LO SP0 ERR UP FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 SP16 ESP RSP SPA S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP FSV TOPC MU1 D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH7 SH8 SH9 STm Fr m2 MU2 WM2 F0 F64 FAB FLO FHI SWF junk D8F D8K SF1 SF2 SF3 SF4 FSEP RFK1 RFK2 ESH m3 ws1 LW1 N70 N57b N43' N44' HDR3 SHA3 SHL3 SHR3 VF3 MU3 WM3 CLEN CFGB BK' LCC DJF BLK BL5 SCB m4 ws2 LW2 N45 N7b N41b N5b N70b N57c N43b N44b MU4 WM4 LBK IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 KP04 WM04 HP4 CLEN' u3' u4' u5' u6' m5 MU5 WM5 SZK5 LC5 rest LR5 EX5 W5 C0V m6 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7 FL6 ARM6 FAR6 MU6 WM6 MI6).
  Qed.

  Lemma frT_extA :
    forall (L : ABase.alayout),
    forall (RNG : footprint),
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (st : PStateA),
    forall (LB : list ablk3),
    forall (LF : list ABase.ablock),
    forall (p : aptrA),
    forall (A cap Lc : Z),
    forall (content : list Z),
    forall (AB lo : Z),
    forall (bitmap : Z),
    let LB' : list ABase.ablock := map to_ablock LB ++ LF in
    forall (CL : zlength content <= cap),
    forall (CAP : cap <= 2 ^ 26),
    forall (L0 : 0 <= Lc),
    forall (L6 : 6 + Lc <= zlength content),
    forall (CAP8 : id (cap mod 8 = 0)),
    forall (EBM : bitmap = hdr_bitmap Lc content),
    forall (el : word),
    forall (ext : list byte),
    forall (LEXT : id (length ext = 4096%nat)),
    let SPE : Z := bv_unsigned sp in
    forall (SAB : SPE <= AB),
    forall (AB47 : AB <= 2 ^ 47),
    forall (TL1 : ATOP + 4096 <= lo),
    forall (LO : lo <= SPE - (1024 + (addr! (2 ^ 17)))),
    forall (SP0 : SPE + 128 = ABase.al_sp0 L),
    forall (GLOBS : glob_shzS m),
    forall (SHWD : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)),
    forall (RLOS : rng RNG lo (SPE - lo)),
    forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)),
    forall (RA1 : 4096 <= bv_unsigned ra),
    forall (SP16 : SPE mod 16 = 0),
    forall (ESP : sp = wz SPE),
    forall (RSP : 0 <= SPE < 2 ^ 64),
    forall (SPA : 704 <= SPE),
    let S1 : Z := tr_s1 SPE in
    forall (S32 : id (S1 mod 32 = 0)),
    forall (TS : SPE - 720 <= S1 <= SPE - 704),
    forall (S32' : S1 mod 16 = 0),
    forall (US1' : bv_unsigned (wz S1) = S1),
    forall (LY1 : id (ABase.al_bot L + 8388608 = ABase.al_top L)),
    forall (LY2 : id (ABase.al_top L mod 4096 = 0)),
    forall (LY3 : id (ABase.al_top L <= 2 ^ 47)),
    forall (LY4 : id (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)),
    forall (LY7 : AddrA.img_hi <= ABase.al_fake L),
    forall (LY8 : ABase.al_fake L + 11571200 <= ATOP),
    forall (TOPB : SPE - 32 <= ABase.al_top L),
    forall (INB' : In (HB p A cap) LB'),
    forall (KQ : id (1 <= cap <= ABase.AREQMAX)),
    forall (B0 : 0 <= cap),
    forall (BT : A + cap <= ATOP),
    forall (BM : id (A mod 16 = 0)),
    forall (ws : list Z),
    forall (fsv top pad : list cell),
    forall (LW : length ws = 75%nat),
    forall (N43 : nth 43 ws 0 = A + 6 + Lc),
    forall (N44 : nth 44 ws 0 = zlength content - 6 - Lc),
    forall (N57 : nth 57 ws 0 = SHB),
    forall (FSZ : cells_size fsv = 104%nat),
    forall (TSZ : Z.of_nat (cells_size top) = SPE - (S1 + 704)),
    forall (EQP : fsv ++ top = pad ++ saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra),
    forall (D8E : id (8 * (SPE / 8) <= SPE < 8 * (SPE / 8) + 8)),
    forall (D8S : id (8 * (S1 / 8) <= S1 < 8 * (S1 / 8) + 8)),
    forall (D8L : id (8 * (lo / 8) <= lo < 8 * (lo / 8) + 8)),
    forall (SH1 : id (2147450880 <= shadow_of (SPE - (2 ^ 17 + 1024)))),
    forall (SH2 : id (shadow_of SPE + 1 <= lo)),
    forall (SH3 : id (shadow_of (S1 - 4112) + 514 = shadow_of S1)),
    forall (SH4 : id (shadow_of (S1 - 4096) + 512 = shadow_of S1)),
    forall (SH5 : id (shadow_of (SPE - (2 ^ 17 + 1024)) <= shadow_of (S1 - 2 ^ 17))),
    forall (SH8 : id (shadow_of S1 + 88 <= shadow_of SPE)),
    forall (SH9 : id (shadow_of (S1 - 2 ^ 17) + 15872 = shadow_of (S1 - 4096))),
    forall (Fr : Z),
    forall (F0 : 0 < Fr),
    forall (F64 : Fr mod 64 = 0),
    forall (FLO : ABase.al_fake L <= Fr),
    forall (FHI : Fr + 2048 <= ABase.al_fake L + 11571200),
    forall (D8F : id (8 * (Fr / 8) <= Fr < 8 * (Fr / 8) + 8)),
    forall (D8K : id (8 * (ABase.al_fake L / 8) <= ABase.al_fake L < 8 * (ABase.al_fake L / 8) + 8)),
    forall (SF1 : id (2147450880 <= shadow_of (ABase.al_fake L))),
    forall (SF2 : id (shadow_of (ABase.al_fake L) <= shadow_of Fr)),
    forall (SF3 : id (shadow_of Fr + 256 <= shadow_of (ABase.al_fake L) + 11571200 / 8)),
    forall (SF4 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= 17594333495296)),
    forall (FSEP : id (Fr + 2048 <= shadow_of Fr \/ shadow_of S1 <= Fr)),
    forall (ESH : forall x : Z, AsanEmbed.shad x = shadow_of x),
    forall (ws1 : list Z),
    forall (v0 v1 v2 c4 c5 c6 c7 v3 v4 v5 v6 : word),
    forall (LW1 : length ws1 = 75%nat),
    forall (N70 : nth 70 ws1 0 = Fr),
    forall (N57b : nth 57 ws1 0 = SHB),
    forall (N43' : nth 43 ws1 0 = nth 43 ws 0),
    forall (N44' : nth 44 ws1 0 = nth 44 ws 0),
    let config : list Z := hdr_config Lc content in
    forall (CLEN : length config = Z.to_nat Lc),
    forall (BK' : id (AddrA.img_hi <= A /\ A + cap <= 2147446784 \/ 17594333495296 <= A /\ A + cap <= ATOP)),
    forall (LCC : 6 + Lc <= cap),
    forall (DJF : id (A + cap <= Fr \/ Fr + 2048 <= A)),
    forall (BLK : id (A + cap <= ATOP /\ 0 <= cap /\ 0 <= Lc /\ 6 + Lc <= cap /\ AddrA.img_hi <= A /\ (A + cap <= Fr \/ Fr + 2048 <= A) /\ (A + cap <= 2147450880 \/ 17594333495296 <= A))),
    forall (BL5 : AddrA.img_hi <= A),
    forall (SCB : shadow_of (A + 2) + 1 <= lo),
    forall (m4 : mem),
    forall (ws2 : list Z),
    forall (a2' a3' : word),
    forall (LW2 : length ws2 = 75%nat),
    forall (N45 : nth 45 ws2 0 = t2_seedA Lc (map (Z_to_bv 8) config)),
    forall (N7b : nth 7 ws2 0 = Fr),
    forall (N41b : nth 41 ws2 0 = A + 2),
    forall (N5b : nth 5 ws2 0 = shadow_of Fr + 60),
    forall (N70b : nth 70 ws2 0 = nth 70 ws1 0),
    forall (N57c : nth 57 ws2 0 = SHB),
    forall (N43b : nth 43 ws2 0 = nth 43 ws1 0),
    forall (N44b : nth 44 ws2 0 = nth 44 ws1 0),
    forall (CB4 : u8ro psegs m4 (A + 2) (map (Z_to_bv 8) config)),
    forall (MI4 : mem_inv psegs m4),
    let R : Z -> Prop :=  fun a : Z => 0 <= a < AddrA.img_hi /\ ~ AddrA.d_tramp_ext <= a < AddrA.d_tramp_ext + 4096 /\ ~ AddrA.d_tramp_armed + 16 <= a < AddrA.d_tramp_armed + 24 /\ a <> AddrA.d_dsl_alloc_armed /\ a <> AddrA.d_fa_ready \/ 2147450880 <= a < 2147450880 + AddrA.img_hi / 8 \/ ABase.in_block LB' a \/ SPE <= a < 2 ^ 47 \/ (exists a' : Z, SPE <= a' < 2 ^ 47 /\ a = shadow_of a') \/ exists a' : Z, ABase.in_fake LB' a' /\ a = shadow_of a' in
    forall (IH8 : 8 * (AddrA.img_hi / 8) <= AddrA.img_hi < 8 * (AddrA.img_hi / 8) + 8),
    forall (SX1 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of (ABase.al_fake L))),
    forall (SX2 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of SPE)),
    forall (SX3 : id (2147450880 + AddrA.img_hi / 8 <= shadow_of lo)),
    forall (SX4 : id (shadow_of lo <= shadow_of (S1 - 4112))),
    forall (SX5 : id (shadow_of Fr + 256 <= shadow_of SPE)),
    forall (SX6 : id (shadow_of (ABase.al_fake L) + 11571200 / 8 <= shadow_of lo)),
    forall (SPH : id (shadow_of SPE <= 17594333495296)),
    forall (FAK' : id (ABase.al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= ABase.al_fake L)),
    forall (FAB2 : id (Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr)),
    forall (KP04 : forall a : Z, 0 <= a < 2 ^ 64 -> R a -> eqon m m4 a),
    forall (WM04 : wmono psegs m m4),
    forall (ST4 : stk psegs m4 lo S1),
    forall (EL4 : rw_cells psegs m4 (AddrA.d_tramp_armed + 16) [C8 el]),
    forall (EXT4 : rw_cells psegs m4 AddrA.d_tramp_ext [CB 4096 ext]),
    forall (HP4 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: LB') m4),
    forall (RTC4 : RtCellsA.rt_cellsA m4),
    forall (RTI4 : CalleeIF6a.rt_imem_slots m4),
    forall (SZK4 : stk_shz0 psegs m4 S1 4112),
    let c0v : Z := t2_c0A Lc (map (Z_to_bv 8) config) in
    forall (CLEN' : Z.of_nat (length config) = Lc),
    ExecF.evtF psegs RNG (fun ms5 : machine_state => exists (t0' t1' t2' a0' a1' a2'0 a3'0 a4' a5' a6' a7' t3' t4' t5' t6' : word) (m5 : mem), ms5 = MS (mkR (wz A_TR_T2RA) (wz S1) gp (wz RATP_A) t0' t1' t2' (wz SPE) (wz S1) a0' a1' a2'0 a3'0 a4' a5' a6' a7' (wz (c0v ≫ 2)) (wz c0v) (wz Lc) (wz Fr) (wz (A + 2)) (wz (shadow_of Fr)) (wz SHB) (wz Fr) (wz (shadow_of Fr + 60)) s11 t3' t4' t5' t6') FR (wz A_TR_T2RA) fc None m5 (seg_rom psegs) /\ munch [(S1 - (16 + 4096), S1); (shadow_of (S1 - (16 + 4096)), shadow_of S1); (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24)] m4 m5 /\ wmono psegs m4 m5 /\ mem_inv psegs m5 /\ stk psegs m5 lo S1 /\ stk_shz0 psegs m5 S1 (16 + 4096) /\ rw_cells psegs m5 (AddrA.d_tramp_armed + 16) [C8 (wz (zlength (sched_ext config)))] /\ exists rest : list byte, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegs m5 AddrA.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]) (MS (mkR (wz A_TR_T2RA) (wz S1) gp (wz RATP_A) v0 v1 v2 (wz SPE) (wz S1) (wz (if Lc <? 3 then 0 else A + 2 + 2)) (wz (if Lc <? 3 then 0 else Lc - 2)) a2' a3' c4 c5 c6 c7 (wz (c0v ≫ 2)) (wz c0v) (wz Lc) (wz Fr) (wz (A + 2)) (wz (shadow_of Fr)) (wz SHB) (wz Fr) (wz (shadow_of Fr + 60)) s11 v3 v4 v5 v6) FR (wz paef_extend_entry) fc None m4 (seg_rom psegs)).
  Proof.
    intros L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB LF p A cap Lc content AB lo bitmap LB' CL CAP L0 L6 CAP8 EBM el ext LEXT SPE SAB AB47 TL1 LO SP0 GLOBS SHWD RLOS RIMG RIMGS RA1 SP16 ESP RSP SPA S1 S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH8 SH9 Fr F0 F64 FLO FHI D8F D8K SF1 SF2 SF3 SF4 FSEP ESH ws1 v0 v1 v2 c4 c5 c6 c7 v3 v4 v5 v6 LW1 N70 N57b N43' N44' config CLEN BK' LCC DJF BLK BL5 SCB m4 ws2 a2' a3' LW2 N45 N7b N41b N5b N70b N57c N43b N44b CB4 MI4 R IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 KP04 WM04 ST4 EL4 EXT4 HP4 RTC4 RTI4 SZK4 c0v CLEN'. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    destruct (Z.ltb_spec Lc 3) as [LT3|GE3].
    - eapply ExecF.evtF_mono.
      + eapply (A_aef_extend_null_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m4 lo el ext);
          rewrite ?US1'; unfold AEF_EXT_STK;
          [exact ST4| lia| lia| exact EL4| exact EXT4| exact MI4| exact SZK4| clear - SH2 SH3 SH8 TS LO; unfold id in *; lia| reflexivity| reflexivity
          | eapply ExecF.rng_sub; [exact RLOS| lia| lia]| exact RIMG].
      + intros ms5 PO. unfold A_aef_extend_post, AEF_EXT_STK in PO. rewrite ?US1' in PO.
        destruct PO as (u0' & u1' & u2' & b0' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3' & u4' & u5' & u6' & m5
                        & -> & MU5 & WM5 & MI5 & ST5 & SZ5 & LC5 & EX5).
        rewrite (MState.ret_pc_even A_TR_T2RA); [| unfold A_TR_T2RA; lia| reflexivity].
        exists u0', u1', u2', b0', b1', b2', b3', b4', b5', b6', b7', u3', u4', u5', u6', m5.
        split; [reflexivity|]. split; [exact MU5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact ST5|].
        split; [exact SZ5|].
        rewrite (sched_ext_short config) by lia.
        cbn [zlength length map app Z.of_nat]. split; [exact LC5|].
        exists ext. split; [unfold id in LEXT; rewrite LEXT; reflexivity| exact EX5].
    - replace (Lc <? 3) with false by (symmetry; apply Z.ltb_ge; lia).
      assert (SRC : bytes_at psegs m4 (A + 2 + 2) (firstn (Z.to_nat (Z.min (Lc - 2) 4096)) (map (Z_to_bv 8) (skipn 2 config)))).
      { apply bytes_at_firstnT. rewrite <- skipn_map. replace (A + 2 + 2) with (A + 2 + Z.of_nat 2) by lia.
        apply bytes_at_skipnT; [exact CB4| rewrite length_map, CLEN; lia]. }
      pose proof (A_ksiteA.blk_factsK AI L RNG (psa_m st) _ m4 p A cap (A + 2 + 2) (Z.min (Lc - 2) 4096) HP4 (or_intror INB')
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (SZP & AWP & RP & WSP).
      assert (SZX : shz psegs m4 AddrA.d_tramp_ext (Z.min (Lc - 2) 4096)).
      { pose proof GLOBS as (_ & _ & _ & _ & _ & _ & _ & _ & GX & _). unfold PAEF_EXT, PAEF_EXT_MAX in GX.
        assert (GX4 : shz0 psegs m4 AddrA.d_tramp_ext 4096).
        { eapply shz0_eqon; [exact GX|]. intros a Ha.
          rewrite nshz_val in Ha by lia. rewrite shadow_of_div in Ha. unfold SHB in Ha.
          apply KP04; [clear - Ha; unfold id in *; Z.div_mod_to_equations; lia| right; left; clear - Ha; unfold id in *; Z.div_mod_to_equations; lia]. }
        exists 0. split; [left; reflexivity|]. rewrite shz_bytes_zero by lia.
        exact (shz0_sub psegs m4 AddrA.d_tramp_ext 4096 AddrA.d_tramp_ext (Z.min (Lc - 2) 4096) ltac:(lia) ltac:(lia) ltac:(lia)
                 ltac:(lia) ltac:(lia) GX4). }
      assert (AWX : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m4 AddrA.d_tramp_ext (Z.min (Lc - 2) 4096)).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB; lia|]. split; [lia|].
        exists AddrA.d_dsl_alloc_armed, AddrA.d____environ. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs. unfold shw in *.
        eapply wr_at_transport; [| exact WM04].
        exact (shw_sub psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO) AddrA.d_dsl_alloc_armed (AddrA.d____environ - AddrA.d_dsl_alloc_armed)
                 ltac:(unfold A_DSLC_LO; lia) ltac:(unfold A_DSLC_LO; lia) ltac:(lia) ltac:(unfold A_DSLC_LO, A_DSLC_HI; lia)
                 ltac:(unfold A_DSLC_LO, A_DSLC_HI; lia) SHWD). }
      assert (WSX : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG AddrA.d_tramp_ext (Z.min (Lc - 2) 4096)).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng. rewrite !ESH.
        eapply ExecF.rng_sub; [exact RIMGS| rewrite !shadow_of_div; clear; Z.div_mod_to_equations; lia
                              | rewrite !shadow_of_div; clear; Z.div_mod_to_equations; lia]. }
      eapply ExecF.evtF_mono.
      + (*      (           ): one sentence per premise *)
        eapply (A_aef_extend_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m4 lo el ext _
                  (A + 2 + 2) (Lc - 2)); rewrite ?US1'; unfold AEF_EXT_STK.
        1: exact ST4.
        1: lia.
        1: unfold HIGHMEM_LO; lia.
        1: lia.
        1: exact S32'.
        1: exact EL4.
        1: exact EXT4.
        1: exact SRC.
        1: rewrite length_firstn, length_map, length_skipn, CLEN; clear - GE3; lia.
        1: lia.
        1: lia.
        1: replace (S1 - (16 + 4096)) with (S1 - 4112) by lia; unfold id in BLK; clear - BLK SX3 SX4 SPH SH8 GE3; unfold id in *; lia.
        1: exact MI4.
        1: exact RTC4.
        1: exact RTI4.
        1: exact SZK4.
        1: exact SZP.
        1: exact AWP.
        1: exact SZX.
        1: exact AWX.
        1: reflexivity.
        1: reflexivity.
        1: lia.
        1: lia.
        1: exact RIMG.
        1: eapply ExecF.rng_sub; [exact RLOS| lia| lia].
        1: exact RP.
        1: exact WSP.
        1: exact WSX.
        all: fail "R30c: an A_aef_extend_spec premise is left".
      + intros ms5 PO. unfold A_aef_extend_post, AEF_EXT_STK in PO. rewrite ?US1' in PO.
        destruct PO as (u0' & u1' & u2' & b0' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3' & u4' & u5' & u6' & m5
                        & -> & MU5 & WM5 & MI5 & ST5 & SZ5 & LC5 & EX5).
        rewrite (MState.ret_pc_even A_TR_T2RA); [| unfold A_TR_T2RA; lia| reflexivity].
        exists u0', u1', u2', b0', b1', b2', b3', b4', b5', b6', b7', u3', u4', u5', u6', m5.
        split; [reflexivity|]. split; [exact MU5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact ST5|].
        split; [exact SZ5|].
        assert (ES : sched_ext config = firstn 4096 (skipn 2 config))
          by (apply sched_ext_firstn_skipn; lia).
        assert (EL : zlength (sched_ext config) = Z.min (Lc - 2) 4096)
          by (rewrite ES; unfold Prelim.zlength; rewrite length_firstn, length_skipn, CLEN; clear - GE3; lia).
        rewrite EL. split; [exact LC5|].
        exists (skipn (Z.to_nat (Z.min (Lc - 2) 4096)) ext).
        split; [rewrite length_skipn; unfold id in LEXT; rewrite LEXT; f_equal; clear - EL GE3;
                unfold Prelim.zlength in EL; lia|].
        rewrite ES.
        replace (map (Z_to_bv 8) (firstn 4096 (skipn 2 config)))
          with (firstn (Z.to_nat (Z.min (Lc - 2) 4096)) (map (Z_to_bv 8) (skipn 2 config))); [exact EX5|].
        rewrite <- firstn_map. rewrite (firstn_min_len 4096%nat).
        f_equal. rewrite length_map, length_skipn, CLEN.
        change 4096%nat with (Z.to_nat 4096). clear - GE3. lia.
  Qed.

  Lemma frag_T_proofA : frag_T_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA.
  Proof.
    unfold frag_T_stmtA.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB
      LF p A cap Lc content AB lo errv bitmap.
    intros HP INB LFB FAKB SMF5 SMF3 SMF0 SMF3b ATR ARES BA FBC CL CAP L0 L6 CAP8 EBM AEF0 DSLC AUX SAB AB47 ST TL1 LO SP0 ERR UP
      MI FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RLOS RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 ETP SP16
      EA0 EA1 EA2 EA3.
    cbv zeta.
    (* ---- context facts ---- *)
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (SPE := bv_unsigned sp) in *.
    assert (ESP : sp = wz SPE) by (subst SPE; symmetry; apply MState.Z_to_bv_bv_unsigned).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. fold SPE in RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LO.
    assert (SPA : 704 <= SPE) by lia.
    pose proof (tr_s1_cases SPE SPA SP16) as (TS & S32).
    set (S1 := tr_s1 SPE) in *.
    assert (TSB : SPE - 720 <= S1 <= SPE - 704) by (clear - TS; unfold id in *; lia). clear TS. rename TSB into TS.
    assert (S32' : S1 mod 16 = 0) by (clear - S32; unfold id in *; Z.div_mod_to_equations; lia).
    assert (US1' : bv_unsigned (Z_to_bv 64 S1) = S1) by (apply MState.unsigned_lit; clear - TS RSP LO TL1 AL; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (LY1 & LY2 & LY3 & LY4 & _ & _ & LY7 & LY8).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in LY7.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L).
    { clear - SP0. unfold id in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold page_size. Z.div_mod_to_equations. lia. }
    assert (INB' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A cap)
                      (map to_ablock LB ++ LF))
      by (apply in_or_app; left; change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A cap)
                                   with (to_ablock (p, A, cap)); apply in_map; exact INB).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP INB')
      as (KQ & (BK & B0 & BT & BM) & BRNG & BSRNG & ABS & _).
    pose proof RTC as (RT_SB & RT_UO & RT_UG & _).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in RT_SB, RT_UO, RT_UG.
    (* ---- T0: the frame, the saves, to __asan_stack_malloc_5's entry ---- *)
    subst a0 a1 a2 a3 tp. rewrite ESP.
    unfold ptarget_run_entry. change (Z_to_bv 64 AddrA.f_target_run) with (Z_to_bv 64 A_TR_T0).
    eapply (A_tr_T0 RNG _ SPE lo (A + 2) Lc (A + 6 + Lc) (zlength content - 6 - Lc) m FR fc);
      [lia| lia| lia| exact SP16| exact ST| exact MI| exact RT_SB| exact RT_UO| exact RT_UG
      | exact RIMG| eapply ExecF.rng_sub; [exact RLOS| lia| lia]|].
    intros m1 ws fsv top pad LW N43 N44 N57 FWS FSZ TSZ EQP FSV TOPC ST1 MU1 WM1 MI1.
    change (tr_s1 SPE) with S1 in FWS, TSZ, FSV, TOPC |- *.
    (* the stack's shadow below and inside the frame, by granules *)
    pose proof (div8_bounds SPE) as D8E. pose proof (div8_bounds S1) as D8S. pose proof (div8_bounds lo) as D8L.
    assert (SHST : 2147450880 <= shadow_of (SPE - (2^17 + 1024)) /\ shadow_of SPE + 1 <= lo
                   /\ shadow_of (S1 - 4112) + 514 = shadow_of S1 /\ shadow_of (S1 - 4096) + 512 = shadow_of S1
                   /\ shadow_of (SPE - (2^17 + 1024)) <= shadow_of (S1 - (2^17))
                   /\ Z.of_nat (nshz (S1 - 4096) 4096) = 512 /\ Z.of_nat (nshz (S1 - 4112) 4112) = 514
                   /\ shadow_of S1 + 88 <= shadow_of SPE
                   /\ shadow_of (S1 - (2^17)) + 15872 = shadow_of (S1 - 4096)).
    { rewrite !nshz_val by lia. rewrite !shadow_of_div. unfold SHB. clear - D8E D8S D8L TS S32 SP16 LO TL1 AL AH RSP SAB AB47. unfold id in *.
      Z.div_mod_to_equations. lia. }
    destruct SHST as (SH1 & SH2 & SH3 & SH4 & SH5 & SH6 & SH7 & SH8 & SH9).
    hideT SH1. hideT SH2. hideT SH3. hideT SH4. hideT SH5. hideT SH8. hideT SH9.
    hideT D8E. hideT D8S. hideT D8L. hideT RA2. hideT RA3. hideT LY1. hideT LY2. hideT LY3. hideT LY4. hideT KQ. hideT S32.
    hideT BM. hideT CAP8.
    (* what the entry facts look like at m1 *)
    assert (RTC1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m1).
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU1| exact WM1|]. intros x Hx.
      (* r2: A_rt_pages is six image ranges by symbol (11-15: one range) *)
      unfold A_hclearA.A_rt_pages in Hx. cbn [outside]. split; [lia| exact I]. }
    assert (HP1 : AHEAPa L RNG (psa_m st) (map to_ablock LB ++ LF) m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU1| exact WM1|].
      constructor; [| constructor]. left; left; cbn [fst snd]; split; lia. }
    assert (STm : forall m', wmono psegs m m' -> stk psegs m' lo SPE)
      by (intros m' WMx; eapply stk_wmono_hi; [exact ST| exact WMx| lia]).
    assert (SZK1 : stk_shz0 psegs m1 S1 4096).
    { unfold stk_shz0 in *. eapply shz0_munchA; [| exact MU1|].
      - eapply (shz0_sub psegs m (SPE - (1024 + (2^17))) (1024 + (2^17))); [lia| lia| lia| lia| lia| exact SZS].
      - cbn [disjoint_from]. rewrite SH6. clear - SH2 SH4 SH8 TS LO TL1 AL. unfold id in *. split; [lia| exact I]. }
    (* ---- __asan_stack_malloc_5(1568): the fresh fake frame Fr, at the head of the heap list ---- *)
    eapply ExecF.evtF_cut.
    { eapply (smallocA_spec AI SMALLOC RNG L (psa_m st) (map to_ablock LB ++ LF) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ FR fc m1 S1 1568 lo);
        [reflexivity| lia| exact HP1| exact (proj1 (proj2 RTC1))| exact (proj1 RTC1)| exact MI1| lia| lia| exact SZK1
        | eapply A_zallocA.stk_mapped; [exact (STm _ WM1)| lia| lia| lia]
        | lia| reflexivity| reflexivity| lia| exact RLO| exact RIMG| exact RFAKE| exact SMF5]. }
    intros ms (Fr & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & FKK & SZK2
               & F0 & F64 & FAB & FLO & FHI & HP2 & SZF & SWF & (j0 & j1 & j2 & junk & RW)).
    rewrite (MState.ret_pc_even A_TR_SM5RA); [| unfold A_TR_SM5RA; lia| reflexivity].
    (* the fresh frame against the image, the shadow band and the stack *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in FHI, LY8, MU2.
    rewrite SH6 in MU2.
    pose proof (div8_bounds Fr) as D8F. pose proof (div8_bounds (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)) as D8K. hideT D8F. hideT D8K.
    assert (SHF : 2147450880 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
                  /\ shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L) <= shadow_of Fr
                  /\ shadow_of Fr + 256 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L) + (11571200 / 8)
                  /\ shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L) + (11571200 / 8) <= 17594333495296
                  /\ (Fr + 2048 <= shadow_of Fr \/ shadow_of S1 <= Fr)).
    { pose proof FAB as FAB'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FAB'.
      rewrite !shadow_of_div. unfold SHB. clear - D8F D8K FLO FHI LY7 LY8 AL AH F64 FAB' TS RSP SAB AB47 LO TL1. unfold id in *.
      Z.div_mod_to_equations. lia. }
    destruct SHF as (SF1 & SF2 & SF3 & SF4 & FSEP). hideT SF1. hideT SF2. hideT SF3. hideT SF4.
    lazymatch type of FSEP with ?T => change (id T) in FSEP end.
    (* the entry facts at m2 *)
    assert (RTC2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m2).
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC1| exact MU2| exact WM2|]. intros x Hx. unfold A_hclearA.A_rt_pages in Hx. cbn [outside].
      clear - Hx LY7 SF1 SH1 SH5 SH9 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia. }
    assert (RTM2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtMemsetA.rt_real_memsetA m2
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP2) RTC2).
    assert (FWS2 : rw_cells psegs m2 S1 (zcells ws)).
    { eapply rw_cells_munchD; [exact FWS| exact MU2|]. rewrite zcells_size, LW. change (Z.of_nat (8 * 75)) with 600.
      cbn [disjoint_from].
      clear - SF4 SH2 SH4 SH8 TS LO TL1 AL LY8. unfold id in *. repeat split; try exact I; lia. }
    pose proof RFAKE as (RFK1 & RFK2 & _).
    assert (ESH : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x = shadow_of x)
      by (intros x; unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
    rewrite ESH in RFK2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in RFK1, RFK2.
    rewrite Z.shiftr_div_pow2 in RFK2 by lia. change (2 ^ 3) with 8 in RFK2.
    (* ---- T1: the frame slot, the header, the frame's shadow, to __asan_set_shadow_00's return ---- *)
    eapply (A_tr_T1 RNG _ SPE S1 Fr (A + 2) Lc (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 5 Fr) j0 j1 j2 junk
              ws m2 FR fc);
      [lia| lia| lia| exact S32| lia| exact F64| lia| exact FSEP| exact RW| exact SZF| exact SWF| exact LW| exact FWS2| exact N57
      | exact RTM2| exact MI2| exact RIMG| eapply ExecF.rng_sub; [exact RFK1| lia| lia]
      | eapply ExecF.rng_sub; [exact RFK2| clear - SF2; unfold id in *; lia| clear - SF3; unfold id in *; lia]
      | eapply ExecF.rng_sub; [exact RLOS| lia| lia]|].
    (* r2 T1 (           ): the 16 free words, then words 70 / 57 / 43 / 44 (no words 5 / 7: r2's T2 writes them), the
       header cells, the shadow's head / locals / tail cells and the filled V shadow *)
    intros m3 ws1 v0 v1 v2 c1 c2 c3 c4 c5 c6 c7 w2 w3 v3 v4 v5 v6 LW1 N70 N57b N43' N44' FWS3 HDR3 SHA3 SHL3 SHR3 VF3 MU3 WM3 MI3.
    (* the input block: its config bytes and its first shadow byte, apart from the fresh frame and the shadow band *)
    set (config := hdr_config Lc content) in *. set (payload := hdr_payload Lc content) in *.
    assert (CLEN : length config = Z.to_nat Lc)
      by (unfold config, hdr_config; rewrite length_firstn, length_skipn; clear - L0 L6; unfold Prelim.zlength in *; lia).
    assert (CFGB : bytes_at psegs m (A + 2) (map (Z_to_bv 8) config)).
    { unfold config, hdr_config. rewrite <- firstn_map, <- skipn_map. apply bytes_at_firstnT.
      replace (A + 2) with (A + Z.of_nat 2) by lia. apply bytes_at_skipnT; [exact BA| rewrite length_map; unfold Prelim.zlength in *; lia]. }
    pose proof BK as BK'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, HIGHMEM_LO in BK'.
    lazymatch type of BK' with ?T => change (id T) in BK' end.
    assert (LCC : 6 + Lc <= cap) by (clear - L6 CL; unfold id in *; unfold Prelim.zlength in *; lia).
    assert (DJF : A + cap <= Fr \/ Fr + 2048 <= A).
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                  (or_intror INB') (or_introl eq_refl) ltac:(discriminate)) as [D|D];
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in D;
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048 in D; clear - D; unfold id in *; lia. }
    lazymatch type of DJF with ?T => change (id T) in DJF end.
    (* the input block against the stack, the fresh frame and the shadow band *)
    assert (BLK : A + cap <= ATOP /\ 0 <= cap /\ 0 <= Lc /\ 6 + Lc <= cap /\ AddrA.img_hi <= A
                  /\ (A + cap <= Fr \/ Fr + 2048 <= A)
                  /\ (A + cap <= 2147450880 \/ 17594333495296 <= A)) by (unfold id in *; clear - BT B0 L0 LCC BK' DJF; unfold id in *; lia).
    lazymatch type of BLK with ?T => change (id T) in BLK end.
    assert (BL5 : AddrA.img_hi <= A) by (unfold id in BLK; tauto).
    assert (CFGB1 : bytes_at psegs m1 (A + 2) (map (Z_to_bv 8) config)).
    { eapply bytes_at_munchD; [exact CFGB| exact MU1|]. rewrite length_map, CLEN. cbn [disjoint_from].
      unfold id in BLK. clear - BLK TS LO TL1 AL. unfold id in *. split; [lia| exact I]. }
    assert (CFGB2 : bytes_at psegs m2 (A + 2) (map (Z_to_bv 8) config)).
    { eapply bytes_at_fk_keepT; [exact CFGB1| exact FKK|]. intros i Hi. rewrite length_map, CLEN in Hi.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A cap).
      split; [exact INB'| cbn; clear - Hi LCC L0; unfold id in *; lia]. }
    assert (CFGB3 : bytes_at psegs m3 (A + 2) (map (Z_to_bv 8) config)).
    { eapply bytes_at_munchD; [exact CFGB2| exact MU3|]. rewrite length_map, CLEN. cbn [disjoint_from].
      unfold id in BLK. clear - BLK TS LO TL1 AL SF1 SF2 SF3 SF4. unfold id in *. repeat split; try exact I; lia. }
    assert (HP3 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: map to_ablock LB ++ LF) m3).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP2| exact MU3| exact WM3|].
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      - left; left; split; lia.
      - right; left. exists (FKBo 5 Fr). split; [left; reflexivity|]. cbn. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048. lia.
      - right; right; right; right. exists 5, Fr, (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5).
        split; [left; reflexivity|]. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048.
        rewrite shadow_of_div. unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. clear - F64. unfold id in *. Z.div_mod_to_equations. lia. }
    assert (SC3 : u8ro psegs m3 (shadow_of (A + 2)) [Z_to_bv 8 0]).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP3 (or_intror INB'))
        as (_ & _ & _ & _ & ABS3 & _).
      assert (CP8 : 8 <= cap) by (clear - LCC CAP8 L0; unfold id in *; Z.div_mod_to_equations; lia).
      specialize (ABS3 0 ltac:(lia) ltac:(lia)). replace (8 * 0 + 8 <=? cap) with true in ABS3 by (symmetry; apply Z.leb_le; lia).
      apply u8ro_oneT; [rewrite shadow_of_div; unfold SHB; unfold id in BK'; clear - BK' B0; unfold id in *; Z.div_mod_to_equations; lia
                       | rewrite shadow_of_div; unfold SHB; unfold id in BK'; clear - BK' B0 AH; unfold id in *; Z.div_mod_to_equations; lia|].
      assert (EQS : shadow_of (A + 2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad A + 0)
        by (rewrite ESH, !shadow_of_div; clear - BM; unfold id in *; Z.div_mod_to_equations; lia).
      rewrite EQS, ABS3. reflexivity. }
    assert (SCB : shadow_of (A + 2) + 1 <= lo)
      by (rewrite shadow_of_div; unfold SHB; unfold id in BK'; clear - BK' B0 AH TL1 AL; unfold id in *; Z.div_mod_to_equations; lia).
    rewrite ESH in BSRNG. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen in BSRNG.
    rewrite Z.shiftr_div_pow2 in BSRNG by lia. change (2 ^ 3) with 8 in BSRNG.
    (* ---- T2: the seed, c0, the config's shadow checks, to                 's entry ---- *)
    eapply (A_tr_T2 RNG _ S1 (A + 2) Lc Fr (shadow_of Fr + 60) (map (Z_to_bv 8) config) ws1 m3 FR fc);
      [lia| lia| exact LW1| exact FWS3| exact N57b| exact CFGB3| rewrite length_map, CLEN; lia| clear - BM; unfold id in *; Z.div_mod_to_equations; lia| lia| lia| exact SC3
      | lia| exact MI3| exact RIMG| eapply ExecF.rng_sub; [exact RLOS| lia| lia]| eapply ExecF.rng_sub; [exact BRNG| lia| lia]
      | eapply ExecF.rng_sub; [exact BSRNG| rewrite !shadow_of_div; clear - BM; unfold id in *; Z.div_mod_to_equations; lia
                                           | rewrite !shadow_of_div; clear - BM LCC CAP8 L0; unfold id in *; Z.div_mod_to_equations; lia]|].
    (* r2 T2: words 45 (seed), 7 (Fr), 41 (cfgA), 5 (V's shadow), then 70 / 57 / 43 / 44 kept *)
    intros m4 ws2 a2' a3' LW2 N45 N7b N41b N5b N70b N57c N43b N44b FWS4 CB4 SC4 MU4 WM4 MI4.
    (* ---- what the prologue keeps: the image but    's two cells and the two flags, the image's shadow, the live
       blocks, the stack above SPE, and the shadow of the last two ---- *)
    set (LB' := map to_ablock LB ++ LF) in *.
    assert (LBK : forall b, In b LB' ->
              AddrA.img_hi <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP
              /\ (ab_addr b + ab_size b <= 2147450880 \/ 17594333495296 <= ab_addr b)).
    { intros b Hb. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb)
        as (BB1 & BB2 & BB3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BB1.
      assert (BKb : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (ab_addr b) (ab_addr b + ab_size b)).
      { subst LB'. apply in_app_or in Hb as [Hb|Hb]; [| exact (LFB b Hb)].
        apply in_map_iff in Hb as ([[p' A'] n'] & <- & Hb'). unfold to_ablock. cbn [fst snd].
        assert (IN' : In (HB p' A' n') (map to_ablock LB ++ LF))
          by (apply in_or_app; left; apply (in_map to_ablock) in Hb'; exact Hb').
        exact (proj1 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP IN')))). }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKb.
      unfold HIGHMEM_LO in BKb. clear - BB1 BB2 BB3 BKb. unfold id in *. lia. }
    set (R := fun a : Z =>
      (0 <= a < AddrA.img_hi /\ ~ (AddrA.d_tramp_ext <= a < AddrA.d_tramp_ext + 4096)
         /\ ~ (AddrA.d_tramp_armed + 16 <= a < AddrA.d_tramp_armed + 24) /\ a <> AddrA.d_dsl_alloc_armed /\ a <> AddrA.d_fa_ready)
      \/ (2147450880 <= a < 2147450880 + AddrA.img_hi / 8)
      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_block LB' a
      \/ (SPE <= a < 2^47)
      \/ (exists a', SPE <= a' < 2^47 /\ a = shadow_of a')
      \/ (exists a', OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake LB' a' /\ a = shadow_of a')).
    (* r2 (           ): the image shadow's end by name; lia reads img_hi / 8 as an atom, bounded here *)
    assert (IH8 : 8 * (AddrA.img_hi / 8) <= AddrA.img_hi < 8 * (AddrA.img_hi / 8) + 8) by (clear; Z.div_mod_to_equations; lia).
    assert (SHX : 2147450880 + AddrA.img_hi / 8 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
                  /\ shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L) + (11571200 / 8) <= shadow_of SPE
                  /\ 2147450880 + AddrA.img_hi / 8 <= shadow_of lo /\ shadow_of lo <= shadow_of (S1 - 4112)
                  /\ shadow_of Fr + 256 <= shadow_of SPE
                  /\ shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L) + (11571200 / 8) <= shadow_of lo
                  /\ shadow_of SPE <= 17594333495296).
    { rewrite !shadow_of_div. unfold SHB. clear - D8E D8K D8L D8F LY7 LY8 FLO FHI TS LO TL1 AL F64 SAB AB47 RSP. unfold id in *.
      pose proof (div8_bounds (S1 - 4112)). Z.div_mod_to_equations. lia. }
    destruct SHX as (SX1 & SX2 & SX3 & SX4 & SX5 & SX6 & SPH). hideT SX1. hideT SX2. hideT SX3. hideT SX4. hideT SX5. hideT SX6. hideT SPH.
    assert (FAK' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 11571200 <= 2147450880
                   \/ 17594333495296 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L).
    { pose proof FAKB as X. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ, HIGHMEM_LO in X. clear - X. unfold id in *. lia. }
    lazymatch type of FAK' with ?T => change (id T) in FAK' end.
    assert (KP1 : forall a, 0 <= a < 2^64 -> R a -> eqon m m1 a).
    { intros a Ha HR. eapply eqon_munchT; [exact MU1| exact WM1| exact Ha|]. cbn [outside]. split; [| exact I].
      destruct HR as [(I1 & _)|[I1|[(b & Hb & Hr)|[I1|[(a' & Ha' & ->)|(a' & (cls & FA & fn & Hin & Hr) & ->)]]]]].
      - clear - IH8 I1 TS LO TL1 AL. unfold id in *. lia.
      - clear - IH8 I1 TS LO TL1 AL. unfold id in *. lia.
      - pose proof (LBK b Hb) as X. clear - X Hr TS LO TL1 AL. unfold id in *. lia.
      - clear - I1. unfold id in *. lia.
      - pose proof (div8_bounds a'). rewrite shadow_of_div. unfold SHB. clear - Ha' TS LO TL1 AL H. unfold id in *. Z.div_mod_to_equations. lia.
      - pose proof (LBK _ Hin) as X. cbn in X. pose proof (div8_bounds a'). rewrite shadow_of_div. unfold SHB.
        clear - X Hr TS LO TL1 AL AH H. unfold id in *. Z.div_mod_to_equations. lia. }
    assert (KP2 : forall a, 0 <= a < 2^64 -> R a -> eqon m1 m2 a).
    { intros a Ha HR.
      destruct HR as [(I1 & _)|[I1|[IB|[I1|[(a' & Ha' & ->)|IF]]]]].
      - eapply eqon_munchT; [exact MU2| exact WM2| exact Ha|]. cbn [outside].
        clear - IH8 I1 LY7 SF1 SH1 SH5 SH9 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - eapply eqon_munchT; [exact MU2| exact WM2| exact Ha|]. cbn [outside]. unfold id in FAK'.
        clear - IH8 I1 FAK' SX1 SX3 SX4 SH3 SH4 SH9 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - split; [apply FKK; [exact Ha| left; exact IB]| apply WM2].
      - eapply eqon_munchT; [exact MU2| exact WM2| exact Ha|]. cbn [outside].
        clear - IH8 I1 LY8 SF4 SH2 SH4 SH8 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - eapply eqon_munchT; [exact MU2| exact WM2| exact Ha|]. cbn [outside]. unfold id in FAK'.
        assert (S' : 2147450880 <= shadow_of SPE <= shadow_of a' /\ shadow_of a' < 17594333495296)
          by (pose proof (div8_bounds a'); rewrite !shadow_of_div; unfold SHB; clear - Ha' D8E H RSP; unfold id in *; Z.div_mod_to_equations; lia).
        clear - S' FAK' SX2 SH1 SH2 SH4 SH5 SH8 SH9 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - split; [apply FKK; [exact Ha| right; exact IF]| apply WM2]. }
    assert (NF : ~ In (FKBo 5 Fr) LB').
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
      apply NoDup_cons_iff in ND. exact (proj1 ND). }
    assert (DJB : forall b, In b LB' -> ab_addr b + ab_size b <= Fr \/ Fr + 2048 <= ab_addr b).
    { intros b Hb. assert (NE : FKBo 5 Fr <> b) by (intros E; subst b; contradiction).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                  (or_introl eq_refl) (or_intror Hb) NE) as [D|D];
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in D;
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048 in D; clear - D; unfold id in *; lia. }
    assert (FAB2 : Fr + 2048 <= 2147450880 \/ 17594333495296 <= Fr).
    { pose proof FAB as X. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        HIGHMEM_LO in X. clear - X. unfold id in *. lia. }
    lazymatch type of FAB2 with ?T => change (id T) in FAB2 end.
    assert (KP3 : forall a, 0 <= a < 2^64 -> R a -> eqon m2 m3 a).
    { intros a Ha HR. eapply eqon_munchT; [exact MU3| exact WM3| exact Ha|]. cbn [outside].
      destruct HR as [(I1 & _)|[I1|[(b & Hb & Hr)|[I1|[(a' & Ha' & ->)|(a' & (cls & FA & fn & Hin & Hr) & ->)]]]]].
      - clear - IH8 I1 FLO LY7 SF1 SF2 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - unfold id in FAB2. clear - IH8 I1 FLO LY7 SX1 SF2 TS LO TL1 AL FHI LY8 FAB2. unfold id in *. repeat split; try exact I; lia.
      - pose proof (LBK b Hb) as X. pose proof (DJB b Hb) as Y.
        clear - X Y Hr SF1 SF2 SF3 SF4 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - clear - IH8 I1 FHI LY8 SX5 SH2 SH8 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - unfold id in FAB2.
        assert (S' : 2147450880 <= shadow_of SPE <= shadow_of a' /\ shadow_of a' < 17594333495296)
          by (pose proof (div8_bounds a'); rewrite !shadow_of_div; unfold SHB; clear - Ha' D8E H RSP; unfold id in *; Z.div_mod_to_equations; lia).
        clear - S' FAB2 SX5 SH2 SH8 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia.
      - pose proof (LBK _ Hin) as X. pose proof (DJB _ Hin) as Y. cbn in X, Y. unfold id in FAB2.
        assert (S' : (shadow_of a' + 1 <= shadow_of Fr \/ shadow_of Fr + 256 <= shadow_of a') /\ 2147450880 <= shadow_of a'
                     /\ shadow_of a' < 17594333495296).
        { pose proof (div8_bounds a'). rewrite !shadow_of_div. unfold SHB. clear - X Y Hr H D8F F64 AH. unfold id in *. Z.div_mod_to_equations. lia. }
        clear - S' FAB2 TS LO TL1 AL. unfold id in *. repeat split; try exact I; lia. }
    assert (KP4 : forall a, 0 <= a < 2^64 -> R a -> eqon m3 m4 a).
    { intros a Ha HR. eapply eqon_munchT; [exact MU4| exact WM4| exact Ha|]. cbn [outside]. split; [| exact I].
      destruct HR as [(I1 & _)|[I1|[(b & Hb & Hr)|[I1|[(a' & Ha' & ->)|(a' & (cls & FA & fn & Hin & Hr) & ->)]]]]].
      - clear - IH8 I1 TS LO TL1 AL. unfold id in *. lia.
      - clear - IH8 I1 TS LO TL1 AL. unfold id in *. lia.
      - pose proof (LBK b Hb) as X. clear - X Hr TS LO TL1 AL. unfold id in *. lia.
      - clear - IH8 I1 TS. unfold id in *. lia.
      - pose proof (div8_bounds a'). rewrite shadow_of_div. unfold SHB. clear - Ha' TS LO TL1 AL H. unfold id in *. Z.div_mod_to_equations. lia.
      - pose proof (LBK _ Hin) as X. cbn in X. pose proof (div8_bounds a'). rewrite shadow_of_div. unfold SHB.
        clear - X Hr TS LO TL1 AL AH H. unfold id in *. Z.div_mod_to_equations. lia. }
    assert (KP04 : forall a, 0 <= a < 2^64 -> R a -> eqon m m4 a)
      by (intros a Ha HR; eapply eqon_transT; [eapply eqon_transT; [eapply eqon_transT; [exact (KP1 a Ha HR)| exact (KP2 a Ha HR)]
                                                                 | exact (KP3 a Ha HR)]| exact (KP4 a Ha HR)]).
    (* the whole image up to                  (only T3 and     write image cells) *)
    assert (KI04 : forall a, 0 <= a < AddrA.img_hi -> eqon m m4 a).
    { intros a Ha.
      assert (O1 : outside [(SPE - 720, SPE)] a) by (cbn [outside]; clear - Ha TS LO TL1 AL; unfold id in *; split; [lia| exact I]).
      assert (O2 : outside [(OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 11571200);
                            (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L),
                             shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L) + (11571200 / 8));
                            (S1 - 4096, S1); (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + 512)] a)
        by (cbn [outside]; clear - Ha LY7 SF1 SH1 SH5 SH9 TS LO TL1 AL; unfold id in *; repeat split; try exact I; lia).
      assert (O3 : outside [(S1, S1 + 600); (Fr, Fr + 2048); (shadow_of Fr, shadow_of Fr + 256)] a)
        by (cbn [outside]; clear - Ha FLO LY7 SF1 SF2 TS LO TL1 AL; unfold id in *; repeat split; try exact I; lia).
      assert (O4 : outside [(S1, S1 + 600)] a) by (cbn [outside]; clear - Ha TS LO TL1 AL; unfold id in *; split; [lia| exact I]).
      assert (Ha' : 0 <= a < 2^64) by lia.
      eapply eqon_transT; [eapply eqon_transT; [eapply eqon_transT|]|].
      - exact (eqon_munchT _ _ _ _ MU1 WM1 Ha' O1).
      - exact (eqon_munchT _ _ _ _ MU2 WM2 Ha' O2).
      - exact (eqon_munchT _ _ _ _ MU3 WM3 Ha' O3).
      - exact (eqon_munchT _ _ _ _ MU4 WM4 Ha' O4). }
    assert (WM04 : wmono psegs m m4) by (eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]| exact WM4]).
    assert (ST4 : stk psegs m4 lo S1) by (eapply stk_subT; [exact (STm _ WM04)| lia]).
    destruct AEF0 as (AEFa & AEFb & (el & AEFc) & (ext & LEXT & AEFd)).
    hideT LEXT.   (*       length ext = 4096%nat, unary: kept from every lia *)
    unfold PAEF_BLOCK, PAEF_EXT in AEFa, AEFb, AEFc, AEFd.
    assert (EL4 : rw_cells psegs m4 (AddrA.d_tramp_armed + 16) [C8 el])
      by (eapply rw_cells_eqon; [exact AEFc| intros a Ha; apply KI04; cbn in Ha; lia]).
    assert (EXT4 : rw_cells psegs m4 AddrA.d_tramp_ext [CB 4096 ext])
      by (eapply rw_cells_eqon; [exact AEFd| intros a Ha; apply KI04; szvm Ha; lia]).
    assert (HP4 : AHEAPa L RNG (psa_m st) (FKBo 5 Fr :: LB') m4).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP3| exact MU4| exact WM4|].
      constructor; [| constructor]. left; left; cbn [fst snd]; split; lia. }
    assert (RTC4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m4).
    { eapply A_hclearA.rt_cellsA_munch; [eapply A_hclearA.rt_cellsA_munch; [exact RTC2| exact MU3| exact WM3|]| exact MU4| exact WM4|];
        intros x Hx; unfold A_hclearA.A_rt_pages in Hx; cbn [outside]; clear - Hx FLO LY7 SF1 SF2 TS LO TL1 AL; unfold id in *;
        repeat split; try exact I; lia. }
    assert (RTI4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeIF6a.rt_imem_slots m4).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP4) as (_ & _ & X1 & X2 & _ & _ & X3 & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeIF6a.rt_imem_slots.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
      split; [exact X1| split; [exact X3| exact X2]]. }
    (* the stack's shadow below S1, zero over    's frame and memcpy's window *)
    assert (SZK4 : stk_shz0 psegs m4 S1 4112).
    { unfold stk_shz0 in *.
      assert (Z16 : shz0 psegs m2 (S1 - 4112) 16).
      { eapply shz0_munchA; [eapply shz0_munchA; [| exact MU1|]| exact MU2|].
        - eapply (shz0_sub psegs m (SPE - (1024 + (2^17))) (1024 + (2^17))); [lia| lia| lia| lia| lia| exact SZS].
        - assert (N2 : Z.of_nat (nshz (S1 - 4112) 16) = 2)
            by (rewrite nshz_val by lia; clear - S32 TS LO TL1 AL; unfold id in *; Z.div_mod_to_equations; lia).
          rewrite N2. cbn [disjoint_from]. clear - SH1 SH2 SH3 SH4 SH5 SH8 SH9 TS LO TL1 AL. unfold id in *. split; [lia| exact I].
        - assert (N2 : Z.of_nat (nshz (S1 - 4112) 16) = 2)
            by (rewrite nshz_val by lia; clear - S32 TS LO TL1 AL; unfold id in *; Z.div_mod_to_equations; lia).
          rewrite N2. cbn [disjoint_from]. unfold id in FAK'.
          clear - SH1 SH2 SH3 SH4 SH5 SH8 SH9 SX1 SX2 SX3 SX4 SX6 SPH FAK' TS LO TL1 AL LY8. unfold id in *. repeat split; try exact I; lia. }
      assert (Z4112 : shz0 psegs m2 (S1 - 4112) (16 + 4096)).
      { apply shz0_app; [lia| lia| lia| clear - S32; unfold id in *; Z.div_mod_to_equations; lia| clear - S32; unfold id in *; Z.div_mod_to_equations; lia| lia
                        | exact Z16|].
        replace (S1 - 4112 + 16) with (S1 - 4096) by lia. exact SZK2. }
      replace (S1 - 4112) with (S1 - (16 + 4096)) in Z4112 by lia.
      eapply shz0_munchA; [eapply shz0_munchA; [exact Z4112| exact MU3|]| exact MU4|];
        replace (S1 - (16 + 4096)) with (S1 - 4112) by lia; rewrite SH7; cbn [disjoint_from];
        unfold id in FAB2; clear - SH3 SH2 SH8 SF1 SF2 SF3 SF4 SX3 SX4 SX6 SPH FAB2 TS LO TL1 AL FLO FHI LY7 LY8; unfold id in *; repeat split; try exact I; lia. }
    (* ----                 (NULL, 0) or (config + 2, config_len - 2): both calls in one post ---- *)
    set (c0v := t2_c0A Lc (map (Z_to_bv 8) config)) in *.
    assert (CLEN' : Z.of_nat (length config) = Lc) by (rewrite CLEN; lia).
    assert (EXT : ExecF.evtF psegs RNG
      (fun ms5 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m5 : word -> option byte),
         ms5 = MS (mkR (wz A_TR_T2RA) (wz S1) gp (wz RATP_A) t0' t1' t2' (wz SPE) (wz S1) a0' a1' a2' a3' a4' a5' a6' a7'
                       (wz (Z.shiftr c0v 2)) (wz c0v) (wz Lc) (wz Fr) (wz (A + 2)) (wz (shadow_of Fr)) (wz SHB) (wz Fr)
                       (wz (shadow_of Fr + 60)) s11 t3' t4' t5' t6')
                  FR (wz A_TR_T2RA) fc None m5 (seg_rom psegs)
         /\ munch [(S1 - (16 + 4096), S1); (shadow_of (S1 - (16 + 4096)), shadow_of S1);
                   (AddrA.d_tramp_ext, AddrA.d_tramp_ext + 4096); (AddrA.d_tramp_armed + 16, AddrA.d_tramp_armed + 24)] m4 m5
         /\ wmono psegs m4 m5 /\ mem_inv psegs m5 /\ stk psegs m5 lo S1 /\ stk_shz0 psegs m5 S1 (16 + 4096)
         /\ rw_cells psegs m5 (AddrA.d_tramp_armed + 16) [C8 (wz (zlength (sched_ext config)))]
         /\ (exists rest, length rest = (4096 - length (sched_ext config))%nat
                          /\ rw_cells psegs m5 AddrA.d_tramp_ext [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]))
      (MS (mkR (wz A_TR_T2RA) (wz S1) gp (wz RATP_A) v0 v1 v2 (wz SPE) (wz S1)
               (wz (if Lc <? 3 then 0 else A + 2 + 2)) (wz (if Lc <? 3 then 0 else Lc - 2)) a2' a3' c4 c5 c6 c7
               (wz (Z.shiftr c0v 2)) (wz c0v) (wz Lc) (wz Fr) (wz (A + 2)) (wz (shadow_of Fr)) (wz SHB) (wz Fr)
               (wz (shadow_of Fr + 60)) s11 v3 v4 v5 v6)
          FR (wz paef_extend_entry) fc None m4 (seg_rom psegs))).
    { (* EXT:                  in both cases *)
      exact (frT_extA L RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB LF p A cap Lc content AB lo bitmap CL CAP L0 L6 CAP8 EBM el ext LEXT SAB AB47 TL1 LO SP0 GLOBS SHWD RLOS RIMG RIMGS RA1 SP16 ESP RSP SPA S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH8 SH9 Fr F0 F64 FLO FHI D8F D8K SF1 SF2 SF3 SF4 FSEP ESH ws1 v0 v1 v2 c4 c5 c6 c7 v3 v4 v5 v6 LW1 N70 N57b N43' N44' CLEN BK' LCC DJF BLK BL5 SCB m4 ws2 a2' a3' LW2 N45 N7b N41b N5b N70b N57c N43b N44b CB4 MI4 IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 KP04 WM04 ST4 EL4 EXT4 HP4 RTC4 RTI4 SZK4 CLEN'). }
    eapply ExecF.evtF_cut; [exact EXT|]. clear EXT.
    intros ms5 (w0' & u1' & u2' & b0' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3' & u4' & u5' & u6' & m5 & -> & MU5 & WM5 & MI5
                & ST5 & SZK5 & LC5 & (rest & LR5 & EX5)).
    hideT LR5.   (*       length rest = (4096 - ..)%nat, unary: kept from every lia *)
    exact (frT_midA L RNG ra sp gp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t6 FR fc m st LB LF p A cap Lc content AB lo errv bitmap HP INB LFB FAKB SMF3 SMF0 SMF3b ATR BA FBC CL CAP L0 L6 CAP8 EBM AEFa AEFb ext LEXT DSLC AUX SAB AB47 TL1 LO SP0 ERR UP FRM SO RTC SZS SWS GLOB GLOBS SHWD PENV RLO RSH RLOS RIMG RIMGS RFAKE RA1 RA2 RA3 CST UMAL UFREE UM1 UM2 SP16 ESP RSP SPA S32 TS S32' US1' LY1 LY2 LY3 LY4 LY7 LY8 TOPB INB' KQ B0 BT BM m1 ws fsv top pad LW N43 N44 N57 FSZ TSZ EQP FSV TOPC MU1 D8E D8S D8L SH1 SH2 SH3 SH4 SH5 SH7 SH8 SH9 STm Fr m2 MU2 WM2 F0 F64 FAB FLO FHI SWF junk D8F D8K SF1 SF2 SF3 SF4 FSEP RFK1 RFK2 ESH m3 ws1 LW1 N70 N57b N43' N44' HDR3 SHA3 SHL3 SHR3 VF3 MU3 WM3 CLEN CFGB BK' LCC DJF BLK BL5 SCB m4 ws2 LW2 N45 N7b N41b N5b N70b N57c N43b N44b FWS4 MU4 WM4 LBK IH8 SX1 SX2 SX3 SX4 SX5 SX6 SPH FAK' FAB2 KP04 KI04 WM04 HP4 CLEN' w0' u1' u2' b0' b1' b2' b3' b4' b5' b6' b7' u3' u4' u5' u6' m5 MU5 WM5 MI5 SZK5 LC5 rest LR5 EX5).
  Qed.
End FrT.
