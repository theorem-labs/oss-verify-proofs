(*            (shared C5               , rules                ):                                   ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                      (md5         ) with the patch list                                (1 patches). lf_post RE-WALKED on the both image (B:L124010 .. L124042): six branches, nineteen reads, three stores (put to frame cell 328, next, left to frame cell 376); the leg ends at the dispatch + 0x388 with no head of its own; the post names the both registers (x17 the address of next, x28 = 2, x24 have, x25 hold, x21 bits). The statement is RE-STATED. *)
(* ZIB_A, arm group LEN (g-residue,           ): LEN's fast path on the dsl ASan image, the leg after inflate_fast's
   call (IbA_LenFast2a's lf_post): from the return to the dispatch, with the shadow addresses lf_pre_a left in the
   callee-saved registers (LFREGS).
   zlib 1.4 (unit-d           , read off                                 , path by                      TFTFTFT): from
   the return + 0x15b0: put = a2 = strm->next_out (frame 152 = &next_out; no spill), next = strm->next_in stored to
   NF + 32 (s7), left = s3 = avail_out, have = s5 = avail_in (s2 = &avail_in), hold = s11 (frame 144 = S + 96),
   bits = s2 (frame 160 = S + 104), s6 = strm (`mv s6,s10`), s10 = in() (frame 400, `mv s10,a3`); `j + 0x364`, the
   head: the shadow byte of mode (frame 360), `sd s3,392(s1)` (left to FA + 392) at + 0x374, the dispatch + 0x378.
   1.3.1 (return + 0x15f0) stored put to frame 288 and kept left / have / hold in other registers. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac rz := f_equal; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia;
  lia.

(* BOTH (b3): the leg after the call on the both image, B:L124010 .. L124042 (+ 0x16fc .. `j + 0x388`). Read off the
   listing: the shadow checks of next_out (s2) and avail_out (s3); put = strm->next_out is STORED to its frame cell
   328 (the both context keeps put there, IbCtx6a's IBMEM.bm_put); a7 = the address of next, reloaded from frame
   cell 472; t3 = 2; next_in's shadow (frame 248); strm (frame 304), &avail_in (frame 256); next = strm->next_in
   stored to NF + 32; left = avail_out stored to its frame cell 376; have = avail_in (s8); hold (s9, through frame
   152); bits (s5, through frame 168); then the dispatch. The ASan leg's head (the shadow check of mode, frame 360)
   and its reload of in() are not on this leg. *)
Lemma lf_post : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word)
    (FA NF ZP S PUT nx left have hold bits : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.LFREGS ZP S R ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 < ZP < 2 ^ 47 -> 0 < S < 2 ^ 47 ->
  0 <= PUT < 2 ^ 63 -> 0 <= nx < 2 ^ 63 -> 0 <= left < 2 ^ 31 -> 0 <= have < 2 ^ 31 -> 0 <= hold < 2 ^ 64 ->
  0 <= bits < 64 ->
  (ZP + 112 <= FA \/ FA + 504 <= ZP) -> (S + 7176 <= FA \/ FA + 504 <= S) ->
  (NF + 40 <= ZP \/ ZP + 112 <= NF + 32) -> (NF + 40 <= S \/ S + 7176 <= NF + 32) ->
  (NF + 40 <= FA \/ FA + 504 <= NF + 32) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 504 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 160) 8 (ZP + 24) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 472) 8 (NF + 32) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 248) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of ZP) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 304) 8 ZP ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 256) 8 (ZP + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 152) 8 (S + 96) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 168) 8 (S + 104) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 24) 8 PUT -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 8 nx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 32) 4 left ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 8) 4 have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 96) 8 hold -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 104) 4 bits ->
  (forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None) ->
  (forall x : word, FA + 328 <= bv_unsigned x < FA + 336 -> M x <> None) ->
  (forall x : word, FA + 376 <= bv_unsigned x < FA + 384 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (NF + 32) 8 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 328)) (Z_to_le_bytes 8 PUT)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32))
                                      (Z_to_le_bytes 8 nx)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 376)) (Z_to_le_bytes 8 left)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 17; 21; 24; 25; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA NF ZP S PUT nx left have hold bits H9 H23 HL HFA HNF HZP HS Hp Hnx Hl Hhv Hh Hb
    DZF DSF DNZ DNS DNF AmF AmZ AmS AmN ZZ ZS C160 C472 C248 C304 C256 C152 C168 CP24 CP0 CP32 CP8 CS96 CS104
    WN WF328 WF376 Rf Rz Rs Rzsh Rsh Rn.
  destruct HL as (G18 & G19 & G20 & G22 & G25).
  pose proof (shz0_cell s6a_segs M ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as ShZ.
  pose proof (shadow_of_range ZP ltac:(lia)) as RZ.
  unfold SHB in RZ, H23.
  pose proof (LayoutA.shadow_apart_or ZP 112 FA 504 ZP AmZ AmF ltac:(lia)) as AZF.
  pose proof (LayoutA.shadow_apart_or ZP 112 NF 64 ZP AmZ AmN ltac:(lia)) as AZN.
  assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (B32 : 0 <= (ZP + 32) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (B8 : 0 <= (ZP + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (B80 : 0 <= (S + 96) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (B88 : 0 <= (S + 104) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  let hide H := (let T := type of H in change (lhd T) in H) in
  hide DZF; hide DSF; hide DNZ; hide DNS; hide DNF; hide AZF; hide AZN.
  unfold lf_A, pcb_disp. symex_pc_lit.
  symexF s6a_segs lfD_C 60%nat [true; false; true; false; true; false]
    (* BOTH: nineteen reads in the listing's order: the shadows of next_out and avail_out; &next_out (160), put;
       the address of next (472); next_in's shadow address (248), that shadow; strm (304), &avail_in (256); next,
       left; the shadows of avail_in and hold; have; the shadow of bits; &hold (152), hold; &bits (168), bits *)
    [RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (ELit 0); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (ELit 0);
     RVal (ELit 0); RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat);
     RVal (EVar 50%nat)]
    [(9, EVar 32%nat); (23, ELit 2147450880); (18, EVar 33%nat); (19, EVar 34%nat); (20, EVar 35%nat);
     (22, EVar 36%nat); (25, EVar 37%nat)]
    [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^60);
     (38%nat, 2^48); (39%nat, 2^63); (40%nat, 2^48); (41%nat, 2^60); (42%nat, 2^48); (43%nat, 2^48);
     (44%nat, 2^63); (45%nat, 2^31); (46%nat, 2^31); (47%nat, 2^48); (48%nat, 2^64); (49%nat, 2^48); (50%nat, 64)]
    NoRegions [FA; (ZP + 24) / 2 ^ 3 + 2147450880; (ZP + 32) / 2 ^ 3 + 2147450880;
               (ZP + 8) / 2 ^ 3 + 2147450880; (S + 96) / 2 ^ 3 + 2147450880; (S + 104) / 2 ^ 3 + 2147450880;
               ZP + 24; PUT; NF + 32; shadow_of ZP; ZP; ZP + 8; nx; left; have; S + 96; hold; S + 104; bits]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x16fc))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd.
  all: try sh_sep.
  all: try sh_sep1.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LFP" G end.
  exists R'.
  split; [symex_pc_lit; rewrite ?szwrap64_32_small in Hms by lia; rewrite ?szwrap32_small in Hms by lia;
          first [exact Hms | match type of Hms with ?T => idtac "HMS-LFP" T end; fail]|].
  split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
  first [fr_done Hfr | match type of Hfr with ?T => idtac "HFR-LFP" T end; fail].
Qed.
End FXG.
