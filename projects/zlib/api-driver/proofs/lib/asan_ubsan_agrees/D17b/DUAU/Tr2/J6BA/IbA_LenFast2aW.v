(*                      (                                                ; owner          ;                   ): D17b/DUAU/Tr2/J6BA/
   IbA_LenFast2aW.v, a FRESH AU text (P2): the WALK lf_pre_a of LEN's fast path, LEN's entry inflateBack+0x1628 to inflate_fast's
   entry (`jal inflate_fast` at inflateBack+0x16f8, ra = lf_A = inflateBack+0x16fc), on the r2 ASan+UBSan image, in the footprint
   form (E1/SymEx2F); and the walk's Local tactics lia_hd / side / fr_done / rz. The non-walk definitions (lhd, lf_A, lfF_C, lfD_C,
   lf_mem1, lfb_mem14, LFREGS) are          's P1 port D17b/DUAU/Tr2/J6BA/IbA_LenFast2a (Required below).
   The 11-15 Both text of this name is replay-REFUSED: never opened, quoted or copied. SOURCES (guard-clean only, five-pattern
   guard on each before reading):
   - the STATEMENT's shape (argument order, hypotheses, result) from its users' call sites: the 11-15 Both
     D17b/Both/J6BA/IbA_LenFast7a.v (        ) l.121-199 (lf_pre_anyA: the call at l.184-198 and its destruct), Both
     IbA_LenFast2b.v (        ; `lf_pre_b := @lf_pre_a`), Both IbA_LenFast2a.v (        ; l.1, l.35: the split), and the AU P1
     port D17b/DUAU/Tr2/J6BA/IbA_LenFast7a.v (                             ,         ; the same call at l.187) ;
   - the definitions it names: Both IbCtx6a.v (          IBFIX x9 = FA, x23 = SHB; IBVARS hold x25 / bits x21 / have x24;
     IBHEAD x17 = NF + 32; pcb_arm LEN = inflateBack+0x1628; ib_fslots 96 = ZP + 32, 152 = S + 96, 160 = ZP + 24, 168 = S + 104,
     248 = shadow_of ZP, 256 = ZP + 8, 304 = ZP, 336 = shadow_of (S + 72), 344 = S + 72; bm_put FA + 328), Both IbFp6a.v
     (          fp_frame472 rng FA 504, fp_ZP, fp_S, fp_shZP, fp_shS, fp_nfslot), the AU P1 port IbA_LenFast2a.v (        );
   - the CODE:          's normalised AU listing                                                    (71d04797) l.1419-1471,
     inflateBack+0x1628 .. +0x16f8 (53 instructions; AU r2 = 11-15 Both up to layout,          's                          );
   - the STRATEGY and the engine kit only (not its numbers or registers: different code): the placed ASan r2 twin
                                                                          (7b282c0b).
   Statement        (                  ); users-first check (round t13 over      +          's P1 tree): the AU P1 users
   IbA_LenFast7a          and IbA_LenFast2b          compile against it. The walk: SymSplitF6a's symF_open (symexF cut open)
   over the 9 branches and 20 fresh loads of the path, then one sentence per side conjunct (                    ), the
   template's shadow / side finishers and register readings. Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.   (* image-free: the cut forms of symexF *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a IbCtx6a IbLib6a IbA_LenFast2a.
Import ListNotations.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
(* proof search only (the ASan twin's      step 3): this text's lia is LiaFastL.lia_fast *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
(* proof search only (the ASan twin's      helper): try first the footprint fact over the access address's base *)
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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the walk's Local tactics (the ASan twin's, generic): a layout disjunction hidden from lia (IbA_LenFast2a.lhd) shown one or
   two at a time; the side goals; the frame-register rest; a zero-extended value *)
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

Section Pre.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF ZP S have hold bits left PUT nx wsize S4 : Z).
  Variable RNG : footprint.
  (* the registers (Both IbCtx6a: IBFIX x9 = FA, IBVARS have x24 / hold x25 / bits x21, IBHEAD x17 = NF + 32, IBFIX x23 = SHB;
     IbA_LenFast7a's F9 V24 V25 V21 H17 F23, in that order) *)
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H24 : getr R 24 = zw have.
  Hypothesis H25 : getr R 25 = zw hold.
  Hypothesis H21 : getr R 21 = zw bits.
  Hypothesis H17 : getr R 17 = zw (NF + 32).
  Hypothesis H23 : getr R 23 = zw SHB.
  (* the ranges (IbA_LenFast7a's eleven: no S4 premise, the AU LEN entry spills nothing) *)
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
  (* the layout (the frame below the saves is 504 bytes on AU) *)
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 504 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DNZ : NF + 40 <= ZP \/ ZP + 112 <= NF + 32.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 504 <= NF + 32.
  Hypothesis AmF : LayoutA.amem_rng FA 504.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  (* the frame cells the walk reads, in the order of their first load (inflateBack+0x1630 .. +0x16f4) *)
  Hypothesis C376 : cell s6a_segs M (FA + 376) 8 left.
  Hypothesis C160 : cell s6a_segs M (FA + 160) 8 (ZP + 24).
  Hypothesis C328 : cell s6a_segs M (FA + 328) 8 PUT.
  Hypothesis C96 : cell s6a_segs M (FA + 96) 8 (ZP + 32).
  Hypothesis C304 : cell s6a_segs M (FA + 304) 8 ZP.
  Hypothesis C248 : cell s6a_segs M (FA + 248) 8 (shadow_of ZP).
  Hypothesis C256 : cell s6a_segs M (FA + 256) 8 (ZP + 8).
  Hypothesis C152 : cell s6a_segs M (FA + 152) 8 (S + 96).
  Hypothesis C168 : cell s6a_segs M (FA + 168) 8 (S + 104).
  Hypothesis C336 : cell s6a_segs M (FA + 336) 8 (shadow_of (S + 72)).
  Hypothesis C344 : cell s6a_segs M (FA + 344) 8 (S + 72).
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cws : cell s6a_segs M (S + 72) 4 wsize.
  Hypothesis WF : forall x : word, FA <= bv_unsigned x < FA + 504 -> M x <> None.
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  (* the footprint (Both IbFp6a's fp_frame472 / fp_ZP / fp_S / fp_shZP / fp_shS / fp_nfslot) *)
  Hypothesis Rf : rng RNG FA 504.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rn : rng RNG (NF + 32) 8.

  (* the walk's preparation, in three sentences (the ASan twin's pre_a / pre_b / pre_c at the AU numbers: the frame is 504
     bytes, the shadow base is x23) *)
  Local Ltac pre_a :=
    pose proof (shz0_cell s6a_segs M ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as ShZ;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 72) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh60;
    pose proof (shadow_of_range ZP ltac:(lia)) as RZ;
    pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60; unfold SHB in RZ, R60, H23.
  Local Ltac pre_b :=
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(lia)) as AZZ;
    pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 ZP AmZ AmS ltac:(lia)) as AZS;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 72) AmS AmZ ltac:(lia)) as A60Z;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 72) AmS AmS ltac:(lia)) as A60S;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 504 ZP AmZ AmF ltac:(lia)) as AZF;
    pose proof (LayoutA.shadow_apart_or S 7176 FA 504 (S + 72) AmS AmF ltac:(lia)) as A60F.
  Local Ltac pre_c AZZ AZS A60Z A60S AZF A60F :=
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B32 : 0 <= (ZP + 32) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B8 : 0 <= (ZP + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B80 : 0 <= (S + 96) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B88 : 0 <= (S + 104) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide DNZ; hide DNS; hide DNF; hide AZZ; hide AZS; hide A60Z; hide A60S; hide AZF; hide A60F;
    unfold pcb_arm; cbn [Z.eqb Pos.eqb TYPE STORED TABLE LEN]; unfold lfb_mem14, lf_A.

  (** LEN's fast path to inflate_fast's entry (have >= 6, left >= 258): from LEN's entry inflateBack+0x1628 (the two tests),
      the six stores behind their shadow checks (next_out = put, avail_out = left, next_in = next, avail_in = have,
      hold, bits: lf_mem1's order; nothing is spilled before them), a0 = strm (frame 304), a1 = wsize (S + 72),
      ra = lf_A; s2 / s3 / s4 / s6 / s9 hold the five shadow addresses the leg after the call reads (LFREGS) *)
  Lemma lf_pre_a :
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom)
                  (mkst R' (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast)
                     (lfb_mem14 M FA ZP S S4 nx have PUT left hold bits) s6a_rom)
      /\ getr R' 1 = zw lf_A /\ getr R' 10 = zw ZP /\ getr R' 11 = zw wsize /\ LFREGS ZP S R'
      /\ (forall q, reg_in q [1; 10; 11; 12; 18; 19; 20; 22; 25]%bv = false -> getr R' q = getr R q).
  Proof using H9 H24 H25 H21 H17 H23 HFA HNF HZP HS Hhv Hh Hb Hl Hp Hnx Hws DZF DSF DZS DNZ DNS DNF
              AmF AmZ AmS AmN ZZ ZS C376 C160 C328 C96 C304 C248 C256 C152 C168 C336 C344 Cnx Cws WF WZ WS
              Rf Rz Rs Rzsh Rsh Rn.
    pre_a. pre_b. pre_c AZZ AZS A60Z A60S AZF A60F. symex_pc_lit.
    symF_open s6a_segs lfF_C 70%nat [false; false; true; false; true; false; true; false; false]
      (* the loads in the machine's order (a second load of a frame cell already read, left at 376 and strm at 304, takes
         no value of its own) *)
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0);
       RVal (EVar 45%nat); RVal (ELit 0); RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat); RVal (ELit 0);
       RVal (EVar 48%nat); RVal (EVar 49%nat)]
      [(9, EVar 32%nat); (24, EVar 33%nat); (25, EVar 34%nat); (21, EVar 35%nat); (17, EVar 36%nat);
       (23, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^31);
       (38%nat, 2^60); (39%nat, 2^63); (40%nat, 2^60); (41%nat, 2^60); (42%nat, 2^60); (43%nat, 2^63);
       (44%nat, 2^60); (45%nat, 2^60); (46%nat, 2^60); (47%nat, 2^60); (48%nat, 2^60); (49%nat, 2^31)]
      NoRegions [FA; have; hold; bits; NF + 32; left; ZP + 24; PUT; ZP + 32; ZP; shadow_of ZP; nx; ZP + 8; S + 96;
                 S + 104; shadow_of (S + 72); S + 72; wsize]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1628))) M s6a_rom) R' HR Hfr Hms.
    (* the six assertions cut into their conjuncts (symF_cut_*: sc 58, pins 6, vb 36, fb 0, rg 21, accs 28; the main goal
       is goal 150), then ONE sentence per conjunct from the last goal down (    ), each leftover tagged 7 and finished by
       the shadow / side tactics *)
    6: symF_cut_acc. 5: symF_cut_sok. 4: symF_cut_fb. 3: symF_cut_vb. 2: symF_cut_pins. 1: symF_cut_sc.
    149: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    148: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    147: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    146: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    145: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    144: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    143: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    142: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    141: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    140: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    139: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    138: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    137: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    136: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    135: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    134: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    133: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    132: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    131: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    130: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    129: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    128: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    127: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    126: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    125: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    124: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    123: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    122: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    121: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    120: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    119: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    118: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    117: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    116: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    115: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    114: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    113: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    112: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    111: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    110: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    109: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    108: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    107: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    106: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    105: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    104: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    103: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    102: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    101: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    100: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    99: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    98: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    97: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    96: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    95: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    94: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    93: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    92: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    91: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    90: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    89: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    88: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    87: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    86: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    85: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    84: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    83: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    82: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    81: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    80: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    79: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    78: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    77: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    76: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    75: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    74: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    73: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    72: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    71: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    70: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    69: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    68: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    67: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
    66: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side) end).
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
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      symex_reg HR (25%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]. }
    fr_done Hfr.
  Qed.
End Pre.
End FXG.
