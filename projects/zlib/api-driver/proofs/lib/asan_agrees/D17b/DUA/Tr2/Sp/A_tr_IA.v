(*                     (                    ): r2 port of         D17b/DUA/Sp/A_tr_IA.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows: ro_CB_relroA's RELRO page: the two 11-15 literals (= 11-15 AddrA.seg2_lo / seg2_hi) by name AddrA.seg2_lo / AddrA.seg2_hi, so they are r2's page and the lemma's exact of ro_CB_relro_namedA (ABase.ARELRO_LO / HI) builds; otherwise statements and proofs as 11-15. *)
(* r1 (      ,                 , seat of              on loan to             ;           ; G2, the ASan ORIGINAL
   (no-patch) image). UNREAD. Nothing here is called proved: a trial build in my tree F/trial/tm5/tree.
   r1 = r0 (            , never built) after             's three answers and one        of about       
   (            's block ..-1989): the two small helpers are CITED, not copied; the RELRO page comes from the
   no-patch image's own fact BY NAME.

   Orig/DUA/Sp/A_tr_IA.v: THE SHARED CORE OF THE PATCHED DUA/Sp/A_tr_IA.v (       's arm 0 walk text,
                                   , 834 lines), FOR THE NO-PATCH IMAGE. The patched text walks arm 0 inside the
   patched dsl_step; it has no twin here (dsl_step is inlined in the no-patch image; arm 0 is       's, with its own
   texts). But thirteen texts under Orig/ Require it for SEVEN names that are not arm 0's walk (my table
                                                                   a87ee8ba, by Require sentence and by use):
     checkNA_sound (with checkNA), i1_vA, i0_WA, set_pc_idIA   A_stgHA, A_tr_RS4A, A_stageA, A_stgSA, A_resetA
     ro_CB_relroA                                              Zd/ZdParamsA2 l.38, Zd/ZdReset2A1 l.171
     strlen_okA, strlen_keptA                                  A_notemsgA, A_notemsgWA, A_serDefA, A_serInfA,
                                                               A_serKcRA, A_serRefA
   THIS TEXT GIVES EXACTLY THOSE NAMES (              "the shared core is the whole piece"), and nothing of arm 0's
   walks, zError, the three leaves or the crc loop (no text under Orig/ in tm5 cites them).

   CITED, NOT COPIED (five names, each an ABBREVIATION onto a text that stands built in the tree; none of the three
   cited texts reaches this one by Require sentences: they are not among the 132 texts of my table):
     checkNA, checkNA_sound   Orig/DUA/Sp/A_wantinfWA.v f4d98b89db94 l.73-78 (same names, same statements)
     set_pc_idIA              Orig/DUA/Sp/ASegKitA.v              l.342, `set_pc_idA` (      's kit)
     strlen_okA, strlen_keptA Orig/DUA/Sp/A_strlenA.v              l.32, l.54 (      )
   VERBATIM (byte copies of line ranges of the patched text, laid by my tool               ; each range is named
   in the comment line before it; they name no address): i1_vA, i0_WA (l.50-51); bytes_at_pristineA (l.265-279).

   === RULING-PENDING (            's        of about        is its line): ONE RESTATED INTERNAL STATEMENT ===
   The patched statement (DUA/Sp/A_tr_IA.v l.282-284) names the RELRO page of the PATCHED ASan image by two literals:
       Lemma ro_CB_relroA : forall (M : word -> option byte) a n bs,
         (forall i, [a1115] <= i < [a1115] -> M (wa i) = None) -> image_bytes psegs a n = Some bs ->
         [a1115] <= a -> a + Z.of_nat n <= [a1115] -> ro_cells psegs M a [CB n bs].
   HERE THE FACT IS STATED BY NAME: [ro_CB_relro_namedA] takes the page from the no-patch image's own layout text,
   Orig/AsanW/ABase.v (        ) l.47-48: `ARELRO_LO`, `ARELRO_HI`; its proof is the patched one after one `unfold`
   of those two names. No number stands in it.
   [ro_CB_relroA] KEEPS THE PATCHED SHAPE WITH LITERALS, because its two citers are the mover's bytes and close its
   two range premises, and their own use of relro_noneA, by `lia` after unfolding ABase's two names on ONE side only
   (Zd/ZdParamsA2 l.38-39, Zd/ZdReset2A1 l.171-172): by name alone both would stop building, and they are not mine
   to edit. Its lower bound is [a1115] here (patched: [a1115]); the upper bound [a1115] stands. IT IS PROVED BY ONE
   `exact ro_CB_relro_namedA`: the kernel accepts that only if the two literals ARE ABase's two values, so another
   image's number cannot build.

   REQUIRES: the patched text's own Require lines (its l.7-27) with the mover's path rule as the Orig citers have
   it (DUA -> Orig.DUA, D6A -> Orig.D6A, DU.Sp.U_u8 / U_u32 / H_u16 -> Orig.DU.Sp; DU.Sp.USpTac, DslSpec, E1,
   spec.zmodel, DslZlib, Common and DUA.Sp.FpKitA stay), ALL of them kept although this core needs fewer: a citer
   that names a library only through this text's closure finds it loaded as before. FOUR Requires more, for what
   is cited: A_strlenA, A_wantinfWA, ASegKitA, Orig/AsanW/ABase. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16.   (* image-free models: u8 / u16 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_u16f.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a Callee6a CalleeI6a RtCellsA CalleeF6a AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_strlenA.     (* cited:       's strlen pair *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wantinfWA.   (* cited: checkNA, checkNA_sound *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA.      (* cited:       's kit, set_pc_idA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.          (* the RELRO page's two bounds, by name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* ---- CITED, NOT COPIED: the patched text's l.41-47 (checkNA, checkNA_sound) stand, same names and statements, in
   Orig/DUA/Sp/A_wantinfWA.v l.73-78; its l.53-54 (set_pc_idIA) is ASegKitA's set_pc_idA (l.342) ---- *)
Abbreviation checkNA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.checkNA.
Abbreviation checkNA_sound := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.checkNA_sound.
Abbreviation set_pc_idIA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASegKitA.set_pc_idA.

(* ---- VERBATIM from DUA/Sp/A_tr_IA.v l.50-51 (            ) ---- *)
Definition i1_vA (v : vmc) : vmc := set_pc v (u8_pc v).
Definition i0_WA (vA : Z) : list (Z * Z) := [(vA + 16, vA + 24)].

(* ---- VERBATIM from DUA/Sp/A_tr_IA.v l.265-279 (            ) ---- *)
(** an image range with no overlay reads as the image (U_zmisc's bytes_at_pristine) *)
Lemma bytes_at_pristineA : forall (M : word -> option byte) a n bs,
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> M x = None) ->
  image_bytes psegs a n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> bytes_at psegs M a bs.
Proof.
  intros M a n. revert a. induction n as [|n IH]; intros a bs HP HI Ha Hn; cbn [image_bytes] in HI.
  - injection HI as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - destruct (seg_rom psegs (wa a)) as [b|] eqn:E; [|discriminate].
    destruct (image_bytes psegs (a + 1) n) as [r|] eqn:E2; [|discriminate]. injection HI as <-.
    pose proof (IH (a + 1) r ltac:(intros x Hx; apply HP; lia) E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. unfold mrd. rewrite (HP (wa a)) by (rewrite wa_unsigned by lia; lia). exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
Qed.

(* ---- RESTATED, RULING-PENDING (the header's block). The fact BY NAME; its proof is one `unfold` of ABase's two
   names, then VERBATIM DUA/Sp/A_tr_IA.v l.286-292 (            ), the patched proof's own lines ---- *)
(** the RELRO page unwritten (relro_noneA's form): its bytes as one readable cell run; the page by ABase's names *)
Lemma ro_CB_relro_namedA : forall (M : word -> option byte) a n bs,
  (forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO <= i
             < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI -> M (wa i) = None) ->
  image_bytes psegs a n = Some bs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO <= a ->
  a + Z.of_nat n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI -> ro_cells psegs M a [CB n bs].
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI.
  intros M a n bs HP HI Hlo Hhi.
  pose proof (image_bytes_length psegs n a bs HI) as L.
  split; [cbn; split; [exact L| exact I]|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
  apply (bytes_at_pristineA M a n bs); [| exact HI| lia| lia].
  intros x Hx. rewrite <- (bv_of_unsigned x) || idtac.
  pose proof (HP (bv_unsigned x) ltac:(lia)) as E. unfold wa in E.
  rewrite Z_to_bv_bv_unsigned in E || rewrite bv_of_unsigned in E || idtac. exact E.
Qed.

(** the same fact in the patched text's shape, with the no-patch page as two literals (the two citers close its
    range premises by `lia`): ONE `exact` of the lemma by name, so the literals are ABase's values or this does not
    build. Patched: [a1115] .. [a1115] *)
Lemma ro_CB_relroA : forall (M : word -> option byte) a n bs,
  (forall i, AddrA.seg2_lo <= i < AddrA.seg2_hi -> M (wa i) = None) -> image_bytes psegs a n = Some bs ->
  AddrA.seg2_lo <= a -> a + Z.of_nat n <= AddrA.seg2_hi -> ro_cells psegs M a [CB n bs].
Proof. exact ro_CB_relro_namedA. Qed.

(* ---- CITED, NOT COPIED: the strlen interceptor's premises and what it hands back are       's two definitions
   (                                    , a byte copy of the patched l.725-755 with the mover's path rule); the
   patched text's two names stay usable through this text, so the six citers stay the mover's bytes ---- *)
Abbreviation strlen_okA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_strlenA.strlen_okA.
Abbreviation strlen_keptA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_strlenA.strlen_keptA.
