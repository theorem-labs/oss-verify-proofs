(*         (ZIB_P,           ): the P twin of        's                   on the plain dsl build: MATCH's byte loop
   and a trip's end (infback.c [:578-581]; P offsets from f_inflateBack,                           ). In the byte loop
   (+0xed0) a0 = from - put (wsize - offset, or - offset: dp - dn here), a2 = the loop's end (put + copy), s11 = put;
   one byte a turn (a3 = put, a4 = the byte). At a trip's end (+0xee8) a0 := length, left := s8 - a1 (left before the
   trip minus copy); length != 0 goes back to MATCH's head, length = 0 sets s8 back to 24 and goes to the dispatch with
   a0 = mode (+0xdcc). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_DistSp IbA_DistCopy1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side_step :=
  first [ match goal with |- context [szwrap 32 ?x] => rewrite (szwrap32_small x) by lia end
        | match goal with |- context [szwrap 64 ?x] => rewrite (szwrap64_small x) by lia end
        | match goal with |- context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) by lia end
        | match goal with |- context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) by lia end
        | match goal with |- context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia] end
        | rewrite Z.sub_0_l
        | rewrite Z.sub_0_r
        | rewrite Z.land_m1_l
        | rewrite Z.land_0_l ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ => rewrite ?szwrap64_32_small by lia; repeat side_step; first [ sep_solve | lia ]
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in symex_reg HR r as Q; rewrite Q; f_equal; repeat side_step; lia.

Definition dcM_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xdb4))] [].
Definition dcDisp_C : cfg := CFG [] [] [] [pcb_disp] [].

(** one byte, and more to come: *put = *from, put++ *)
Lemma dc_byte_more : forall (M : word -> option byte) (R : bvmap 5 word) (P dp dn E byte : Z),
  getr R 10 = zw (dp - dn) -> getr R 12 = zw E -> getr R 26 = zw P ->
  1 <= P -> P + 1 < E -> E < 2 ^ 63 -> 0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 ->
  1 <= P + (dp - dn) -> P + (dp - dn) + 1 < 2 ^ 63 ->
  0 <= byte < 256 -> cell DPImg.psegs M (P + (dp - dn)) 1 byte ->
  (forall x : word, P <= bv_unsigned x < P + 1 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dc_L) M s6p_rom)
                (mkst R' (zw dc_L) (wbytes M (zw P) (Z_to_le_bytes 1 byte)) s6p_rom)
    /\ getr R' 26 = zw (P + 1)
    /\ (forall q, reg_in q [13; 14; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R P dp dn E byte H10 H12 H27 HP HPE HE Hdp Hdn Hd Hd1 Hby Cby WP.
  unfold dc_L. symex_pc_lit.
  symex DPImg.psegs dcL_C 20%nat [true] [RVal (EVar 36%nat)]
    [(10, ESub (EVar 32%nat) (EVar 33%nat)); (12, EVar 34%nat); (26, EVar 35%nat)]
    [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 256)]
    NoRegions [dp; dn; E; P; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xe5c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DBM" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (26%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the last byte: on to the trip's end *)
Lemma dc_byte_last : forall (M : word -> option byte) (R : bvmap 5 word) (P dp dn byte : Z),
  getr R 10 = zw (dp - dn) -> getr R 12 = zw (P + 1) -> getr R 26 = zw P ->
  1 <= P -> P + 1 < 2 ^ 63 -> 0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 ->
  1 <= P + (dp - dn) -> P + (dp - dn) + 1 < 2 ^ 63 ->
  0 <= byte < 256 -> cell DPImg.psegs M (P + (dp - dn)) 1 byte ->
  (forall x : word, P <= bv_unsigned x < P + 1 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dc_L) M s6p_rom)
                (mkst R' (zw dc_E) (wbytes M (zw P) (Z_to_le_bytes 1 byte)) s6p_rom)
    /\ getr R' 26 = zw (P + 1)
    /\ (forall q, reg_in q [13; 14; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R P dp dn byte H10 H12 H27 HP HP1 Hdp Hdn Hd Hd1 Hby Cby WP.
  unfold dc_L, dc_E. symex_pc_lit.
  symex DPImg.psegs dcE_C 20%nat [false] [RVal (EVar 35%nat)]
    [(10, ESub (EVar 32%nat) (EVar 33%nat)); (12, EAdd (EVar 34%nat) (ELit 1)); (26, EVar 34%nat)]
    [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 256)]
    NoRegions [dp; dn; P; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xe5c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DBL" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (26%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(* zlib 1.4 (                 , STATEMENT EDITS, read off inflateBack + 0xe74 .. + 0xe84, + 0x520): the trip's
   end goes back to the loop's top dc_T = + 0xdb4 (IbA_DistCopy1p; 1.3.1: dist_M); the temporary holding left is
   s11 (x27; 1.3.1: s8), so the last trip reloads strm from 8(sp) (`ld s11,8(sp)`) where 1.3.1 set `s8 = 24`:
   dc_end_done takes the spill cell and gives `x27 = ZP` *)
(** the trip's end with length left: left := s11 - copy, back to the loop's top *)
Lemma dc_end_more : forall (M : word -> option byte) (R : bvmap 5 word) (S L c len : Z),
  getr R 19 = zw S -> getr R 27 = zw L -> getr R 11 = zw c ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= c <= L -> L < 2 ^ 31 -> 0 < len < 2 ^ 31 ->
  cell DPImg.psegs M (S + 108) 4 len ->
  exists R', msteps DPImg.psegs (mkst R (zw dc_E) M s6p_rom) (mkst R' (zw dc_T) M s6p_rom)
    /\ getr R' 20 = zw (L - c)
    /\ (forall q, reg_in q [10; 20]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S L c len H26 H24 H11 HS HS2 HSa Hc HL Hl Cl.
  unfold dc_E, dc_T. symex_pc_lit.
  symex DPImg.psegs dcM_C 5%nat [true] [RVal (EVar 35%nat)] [(19, EVar 32%nat); (27, EVar 33%nat); (11, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31)]
    NoRegions [S; L; c; len] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xe74))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DEM" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (20%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the trip's end with length 0: left := s11 - copy, strm back in s11 from FR + 8, a0 = mode, the dispatch *)
Lemma dc_end_done : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP L c mode : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw L -> getr R 11 = zw c ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < ZP < 2 ^ 63 ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= c <= L -> L < 2 ^ 31 -> 0 <= mode < 2 ^ 31 ->
  cell DPImg.psegs M (S + 108) 4 0 -> cell DPImg.psegs M (S + 8) 4 mode -> cell DPImg.psegs M (FR + 8) 8 ZP ->
  exists R', msteps DPImg.psegs (mkst R (zw dc_E) M s6p_rom) (mkst R' (zw pcb_disp) M s6p_rom)
    /\ getr R' 10 = zw mode /\ getr R' 20 = zw (L - c) /\ getr R' 27 = zw ZP
    /\ (forall q, reg_in q [10; 20; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP L c mode H2 H26 H24 H11 HFR HFRa HZ HS HS2 HSa Hc HL Hm Cl Cm C8.
  unfold dc_E, pcb_disp. symex_pc_lit.
  symex DPImg.psegs dcDisp_C 12%nat [false] [RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 35%nat)]
    [(19, EVar 32%nat); (27, EVar 33%nat); (11, EVar 34%nat); (2, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)]
    NoRegions [S; L; c; mode; FR; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xe74))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DED" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|].
  split; [regv HR (20%bv : reg)|].
  split; [let Q := fresh "Q" in symex_reg HR (27%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
