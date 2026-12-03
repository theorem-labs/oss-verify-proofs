(*                     (claim A_A18, part                                    ;           's rulings                    and
                     , the     's          ): D17b/DUA/Tr2/Sp/A18_uhdrA, the A18 helper of     LOCAL restatements from        
   D17b/DU/Sp/U_header.v (UBSan, 170 KB, not ported to r2), so that the ASan A18 parts do not import U_header.
   Names taken from        's A18_* .glob R lines (A18_tlA / ihA / nhA / topA): igh_facts, header_line, zline_inf_header,
   header_line_len, header_line_bytes (here) and ib_lookup_update_same (the placed                         , not a copy);
   lrx_t / lrx_ihdr / minvo_ihdr are comment-only, not ported (they are stated over the UBSan image).
   Each declaration: U_header's text (l.243-253, 272-292) word for word, with `Local` in front (relabel_a1 changes nothing:
   no image literal); its closure inside U_header (                     over U_header.glob) is these 5 alone, no Section
   premise. Imports: the subset of U_header l.4-35 these 5 reference, all placed in       (                            
   for the pp_zline tactic), EXCEPT U_header's D17b/DU/Sp/U_fr_note:       holds that text unbuilt (no .vo), and its
   built twin                          imports the UBSan image (DUImg, AddrU, ArmStmtP). So the 3 lemmas header_line_len
   needs from it (udigits_aux_length, udecZ_length, sdecZ_length) are     LOCAL copies too, word for word from        
                          l.99-111, as the placed ASan text                            already does (l.30-37).
   Strings.String is imported FIRST (as A24_linesA l.15), so List's [length] wins. The file-local Ltac line of U_header
   l.38 is kept. Use the names qualified: A18_uhdrA.header_line, ...
   STATEMENT DIFF against         (                , each statement cut at its first Proof. token, byte for byte): all 8
   SAME (igh_facts, header_line, zline_inf_header, header_line_len, header_line_bytes vs U_header; udigits_aux_length,
   udecZ_length, sdecZ_length vs U_fr_note); the only difference is the `Local ` prefix of each declaration. The proofs
   are the source's, unchanged. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts LibInvD.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(**     LOCAL copies from         D17b/DU/Sp/U_fr_note.v l.99-111 (word for word) *)
Local Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Local Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Local Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

(** inflateGetHeader's model: the state keeps its blocks; the record is the same or gets done = 0; Z_OK names the header *)
Local Lemma igh_facts : forall st hid h st' rc h', InflateApi2.inflateGetHeader_m st hid h = (st', rc, h') ->
  inf_blks st' = inf_blks st /\ (h' = h \/ h' = gzh_set_done h 0) /\ (rc = Z_OK \/ rc = Z_STREAM_ERROR)
  /\ (rc = Z_OK -> is_head st' = hid) /\ (rc <> Z_OK -> st' = st).
Proof.
  intros st hid h st' rc h' E. unfold InflateApi2.inflateGetHeader_m in E.
  destruct (Inflate.inflateStateCheck st); [injection E as <- <- <-; unfold Z_OK, Z_STREAM_ERROR; repeat split; auto; intros X; discriminate X|].
  destruct (Z.land (is_wrap st) 2 =? 0); [injection E as <- <- <-; unfold Z_OK, Z_STREAM_ERROR; repeat split; auto; intros X; discriminate X|].
  injection E as <- <- <-. split; [reflexivity|]. split; [right; reflexivity|]. split; [left; reflexivity|].
  split; [reflexivity| intros X; exfalso; apply X; reflexivity].
Qed.

(** the note's line: dsl.c "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d\n" *)
Local Definition header_line (wb em nm cm rc : Z) : list Z :=
  s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ nl.
Local Lemma zline_inf_header : forall wb em nm cm rc, -2^31 <= wb < 2^31 -> 0 <= em < 2^32 -> 0 <= nm < 2^32 -> 0 <= cm < 2^32 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_header_wb [PA_i wb; PA_u em; PA_u nm; PA_u cm; PA_i rc]
    (s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.
Local Lemma header_line_len : forall wb em nm cm rc, 1 <= zlength (header_line wb em nm cm rc) <= 239.
Proof.
  intros wb em nm cm rc. unfold header_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (udecZ_length em) as L2. pose proof (udecZ_length nm) as L3. pose proof (udecZ_length cm) as L4.
  pose proof (sdecZ_length rc) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ em). generalize dependent (udecZ nm). generalize dependent (udecZ cm).
  generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Local Lemma header_line_bytes : forall wb em nm cm rc, Forall (fun ch => 0 <= ch < 256) (header_line wb em nm cm rc).
Proof.
  intros wb em nm cm rc. unfold header_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
