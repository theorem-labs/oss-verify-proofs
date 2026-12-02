(*            (shared C5               , rules               ):                                  ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, arm group LEN (g-residue,           ): LEN's fast path on the dsl ASan image, the machine's straight-line
   legs around inflate_fast's call (the ASan twin of                   ), in the footprint form (          ):
   - lf_pre_a / lf_pre_b: from LEN's entry +0x14e8 (have >= 6, left >= 258) to inflate_fast's entry: strm's next_out /
     avail_out / next_in / avail_in and the state's hold / bits stored, each behind its shadow check (the field
     addresses come from the frame, their shadow bytes are computed off s8); whave = wsize - left when whave < wsize
     (lf_pre_b); a0 = strm, a1 = wsize, ra = the return +0x15f0. The shadow addresses stay in s3 / s9 / s4 / s5 / s6
     and &avail_in in s2 (LFREGS) for the leg after the call;
   - lf_post: from that return to the dispatch: put (frame 288), next (NF + 32), have, hold, bits and left read back
     from strm / state, s9 = in_desc (frame 392), s4 = S + 144 (frame 360). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a.
Import ListNotations.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
(*                step 3 (proof search only): this text's lia is LiaFastL.lia_fast (         ed.4) *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
(*                speed helper (proof search only): try first the footprint fact over the access address's base *)
Local Ltac acc_pick :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?A / 2 ^ 3 + ?c), ?n) =>
      let X := lazymatch A with ?X + _ => X | _ => A end in
      lazymatch goal with
      | H : rng RNG (X / 2 ^ 3 + c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (X / 2 ^ 3 + c) len _ n); [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?A, ?n) =>
      let X := lazymatch A with ?X + _ => X | _ => A end in
      lazymatch goal with
      | H : rng RNG X ?len |- _ => eapply (rng_acc_litZ RNG X len _ n); [exact H | reflexivity | lia | lia]
      end
  end.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* a layout disjunction hidden from lia (each one doubles every lia call's work); lia_hd shows lia one or two of them
   at a time *)
Definition lhd (P : Prop) : Prop := P.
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
Local Ltac rz := f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia.

(* inflate_fast's return address in LEN. zlib 1.4 (unit-d           ): `jal inflate_fast` is at + 0x15ac, so the
   return is + 0x15b0 (1.3.1: + 0x15f0) *)
Definition lf_A : Z := (addr! (AddrA.f_inflateBack + 0x15b0)).
Definition lfF_C : cfg := CFG [] [] [] [AddrA.f_inflate_fast] [].
Definition lfD_C : cfg := CFG [] [] [] [pcb_disp] [].

(* the stores before the call, in the machine's order (kept as it was: J6A's inflate walks InflA_LenF* / InflG1DiA*
   cite it) *)
Definition lf_mem1 (M : word -> option byte) (ZP S nx have PUT left hold bits : Z) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (ZP + 24)) (Z_to_le_bytes 8 PUT)) (zw (ZP + 32))
                                                 (Z_to_le_bytes 4 left))
                                         (zw ZP) (Z_to_le_bytes 8 nx)) (zw (ZP + 8)) (Z_to_le_bytes 4 have))
                 (zw (S + 96)) (Z_to_le_bytes 8 hold)) (zw (S + 104)) (Z_to_le_bytes 4 bits).

(* inflateBack's own chain at zlib 1.4 (unit-d           ): LEN's entry first spills s4 to frame 240
   (`sd s4,240(s1)` at + 0x14d4); put comes from a2; then lf_mem1's six stores *)
Definition lfb_mem14 (M : word -> option byte) (FA ZP S S4 nx have PUT left hold bits : Z) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 240)) (Z_to_le_bytes 8 S4))
                                                         (zw (ZP + 24)) (Z_to_le_bytes 8 PUT))
                                                 (zw (ZP + 32)) (Z_to_le_bytes 4 left))
                                         (zw ZP) (Z_to_le_bytes 8 nx)) (zw (ZP + 8)) (Z_to_le_bytes 4 have))
                 (zw (S + 96)) (Z_to_le_bytes 8 hold)) (zw (S + 104)) (Z_to_le_bytes 4 bits).

(* the registers the leg after the call reads, set by the leg before it (callee-saved across inflate_fast). zlib 1.4:
   s2 = &avail_in, s3 / s4 / s6 / s5 / s8 = the shadow bytes' addresses of next_out / avail_out / avail_in / hold / bits,
   s10 = strm *)
Definition LFREGS (ZP S : Z) (R : bvmap 5 word) : Prop :=
  getr R 18 = zw (ZP + 8) /\ getr R 19 = zw ((ZP + 24) / 2 ^ 3 + 2147450880)
  /\ getr R 20 = zw ((ZP + 32) / 2 ^ 3 + 2147450880) /\ getr R 22 = zw ((ZP + 8) / 2 ^ 3 + 2147450880)
  /\ getr R 21 = zw ((S + 96) / 2 ^ 3 + 2147450880) /\ getr R 24 = zw ((S + 104) / 2 ^ 3 + 2147450880)
  /\ getr R 26 = zw ZP.

Section Pre.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF ZP S have hold bits left PUT nx wsize S4 : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H21 : getr R 21 = zw have.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  Hypothesis H25 : getr R 25 = zw SHB.
  Hypothesis H12 : getr R 12 = zw PUT.
  Hypothesis H22 : getr R 22 = zw ZP.
  Hypothesis H20 : getr R 20 = zw S4.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hhv : 6 <= have < 2 ^ 31.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hl : 258 <= left < 2 ^ 31.
  Hypothesis Hp : 0 <= PUT < 2 ^ 63.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hws : 0 <= wsize < 2 ^ 31.
  Hypothesis HS4 : 0 <= S4 < 2 ^ 64.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 472 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DNZ : NF + 40 <= ZP \/ ZP + 112 <= NF + 32.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 472 <= NF + 32.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C392 : cell s6a_segs M (FA + 392) 8 left.
  Hypothesis C152 : cell s6a_segs M (FA + 152) 8 (ZP + 24).
  Hypothesis C72 : cell s6a_segs M (FA + 72) 8 (ZP + 32).
  Hypothesis C248 : cell s6a_segs M (FA + 248) 8 (shadow_of ZP).
  Hypothesis C256 : cell s6a_segs M (FA + 256) 8 (ZP + 8).
  Hypothesis C144 : cell s6a_segs M (FA + 144) 8 (S + 96).
  Hypothesis C160 : cell s6a_segs M (FA + 160) 8 (S + 104).
  Hypothesis C320 : cell s6a_segs M (FA + 320) 8 (shadow_of (S + 72)).
  Hypothesis C328 : cell s6a_segs M (FA + 328) 8 (S + 72).
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cws : cell s6a_segs M (S + 72) 4 wsize.
  Hypothesis WF : forall x : word, FA <= bv_unsigned x < FA + 472 -> M x <> None.
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rn : rng RNG (NF + 32) 8.

  (*                speed edit (proof only): the old `pre` (3.6 s u in one sentence) as three sentences pre_a; pre_b;
     pre_c, same tactics in the same order *)
  Local Ltac pre_a :=
    pose proof (shz0_cell s6a_segs M ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as ShZ;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 72) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh60;
    pose proof (shadow_of_range ZP ltac:(lia)) as RZ;
    pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60; unfold SHB in RZ, R60, H25.
  Local Ltac pre_b :=
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(lia)) as AZZ;
    pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 ZP AmZ AmS ltac:(lia)) as AZS;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 72) AmS AmZ ltac:(lia)) as A60Z;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 72) AmS AmS ltac:(lia)) as A60S;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 472 ZP AmZ AmF ltac:(lia)) as AZF;
    pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 72) AmS AmF ltac:(lia)) as A60F.
  Local Ltac pre_c AZZ AZS A60Z A60S AZF A60F :=
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B32 : 0 <= (ZP + 32) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B8 : 0 <= (ZP + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B80 : 0 <= (S + 96) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B88 : 0 <= (S + 104) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide DNZ; hide DNS; hide DNF; hide AZZ; hide AZS; hide A60Z; hide A60S; hide AZF; hide A60F;
    unfold pcb_arm; cbn [Z.eqb Pos.eqb TYPE STORED TABLE LEN]; unfold lfb_mem14, lf_A.

  (** LEN's fast path to inflate_fast's entry (have >= 6, left >= 258). zlib 1.4: from LEN's entry + 0x14d4 (the s4
      spill, the two tests), the six stores behind their shadow checks, a0 = strm (s10), a1 = wsize, ra = + 0x15b0.
      There is no whave / wsize compare before the call at 1.4 (1.3.1's lf_pre_b has no 1.4 counterpart) *)
  Lemma lf_pre_a :
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom)
                  (mkst R' (zw AddrA.f_inflate_fast) (lfb_mem14 M FA ZP S S4 nx have PUT left hold bits) s6a_rom)
      /\ getr R' 1 = zw lf_A /\ getr R' 10 = zw ZP /\ getr R' 11 = zw wsize /\ LFREGS ZP S R'
      /\ (forall q, reg_in q [1; 10; 11; 12; 18; 19; 20; 21; 22; 24; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H21 H26 H18 H23 H25 H12 H22 H20 HFA HNF HZP HS Hhv Hh Hb Hl Hp Hnx Hws HS4 DZF DSF DZS DNZ DNS DNF
              AmF AmZ AmS AmN ZZ ZS C392 C152 C72 C248 C256 C144 C160 C320 C328 Cnx Cws WF WZ WS
              Rf Rz Rs Rzsh Rsh Rn.
    pre_a. pre_b. pre_c AZZ AZS A60Z A60S AZF A60F. symex_pc_lit.
    symF_open s6a_segs lfF_C 70%nat [false; false; true; false; true; false; true; false; false]
      (* a second load of a frame cell already read (left at 392, &avail_in at 256) takes no value of its own *)
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat);
       RVal (ELit 0); RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat); RVal (ELit 0);
       RVal (EVar 48%nat); RVal (EVar 49%nat)]
      [(9, EVar 32%nat); (21, EVar 33%nat); (27, EVar 34%nat); (18, EVar 35%nat); (23, EVar 36%nat);
       (25, ELit 2147450880); (12, EVar 39%nat); (22, EVar 41%nat); (20, EVar 50%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^31);
       (38%nat, 2^60); (39%nat, 2^63); (40%nat, 2^60); (41%nat, 2^60); (42%nat, 2^60); (43%nat, 2^63);
       (44%nat, 2^60); (45%nat, 2^60); (46%nat, 2^60); (47%nat, 2^60); (48%nat, 2^60); (49%nat, 2^31);
       (50%nat, 2^64)]
      NoRegions [FA; have; hold; bits; NF + 32; left; ZP + 24; PUT; ZP + 32; ZP; shadow_of ZP; nx; ZP + 8; S + 96;
                 S + 104; shadow_of (S + 72); S + 72; wsize; S4]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x14d4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    32: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    31: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    30: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    29: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    28: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    27: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    26: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    25: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    24: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    23: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    22: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    21: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    20: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    19: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    18: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    17: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    16: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    40: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    39: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    38: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    37: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    36: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    35: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    34: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    33: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    32: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    31: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    65: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    64: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    63: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    62: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    61: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    60: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    59: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    58: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    57: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    56: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    55: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    54: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    53: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    52: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    51: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    50: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    49: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    48: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    47: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    46: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    45: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    44: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    43: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    42: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    41: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    40: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    39: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    38: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    37: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    36: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    35: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    34: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    33: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    32: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    31: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LFA" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LFA" T end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split.
    { unfold LFREGS.
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity. }
    fr_done Hfr.
  Qed.

End Pre.
End FXG.
