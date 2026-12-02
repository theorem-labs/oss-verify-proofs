(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_En4a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): the entry, part 4 (+0x278 .. +0x46c;             ), from en_C to the
   dispatch head pca_disp: the frame's CONST slots (ia_fslots, all but 488 / 528, which part 2 wrote), the VAR cells
   put (448 := next_out), out (376 := avail_out), ret (296 := Z_OK), and the C locals in registers: left (t5 :=
   avail_out), have (s8 := avail_in), hold (s10 := state->hold), bits (s3 := state->bits), with t3 = state + 92,
   t4 = state + 24, t6 = state + 48. Each load behind its shadow check. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_En3a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
(* never `reflexivity` on a shadow_of goal: rewrite it to the division form first (InflA_En2a's lesson) *)
Local Ltac rgv :=
  lazymatch goal with
  | |- context [shadow_of] =>
      unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; first [reflexivity | f_equal; lia]
  | |- context [szwrap] => f_equal; rewrite ?szwrap32_small by lia; lia
  | |- _ => first [ reflexivity | f_equal; lia ]
  end.
Local Ltac slot :=
  rewrite ?word_le_ZA;
  repeat (first [ apply cell_write_same_eqA;
                  [lia | first [ reflexivity | f_equal; lia
                               | rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ]
                   | lia | cbn; lia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | cbn; lia | lia | cbn; lia
                                                                           | cbn; lia] ]).
(*     (         ): symexF's access goals first by the rng fact of the address's own base (the engine's path tries
   every rng fact with lia over the whole context: 38 s for this file's run): an address lo or lo + k against rng lo,
   a shadow byte P / 2 ^ 3 + c' or (P + k) / 2 ^ 3 + c' against rng (P / 2 ^ 3 + c), each bound by lia over that fact
   alone. symexF_acc_hook0 (E1/SymEx2F's fast-path hook, text-local here): IbFp6a's shadow_of branch first, as IbFp6a
   sets it, then acc_own; when neither fits, symexF_acc's own path runs as before. *)
Local Ltac acc_own :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?E, ?n) =>
      first
        [ match goal with
          | H : rng RNG ?lo ?len |- _ =>
              first [ constr_eq E lo | lazymatch E with lo + _ => idtac end ];
              eapply (rng_acc_litZ RNG lo len E n); [exact H | reflexivity | clear - H; lia | clear - H; lia]
          end
        | match goal with
          | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
              lazymatch E with P / 2 ^ 3 + _ => idtac | (P + _) / 2 ^ 3 + _ => idtac end;
              eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n);
                [exact H | reflexivity | clear - H; lia | clear - H; Z.div_mod_to_equations; lia]
          end ]
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ lazymatch goal with
          | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
          end
        | acc_own ].

(** the slots the CONST block writes, in the code's order (offset from FA, value).
    zlib 1.4 (                 ): read off the listing (+0x270 .. +0x46c): 59 stores; next_in (496) and next_out (424)
    are stored here, the fake frame goes to 416, the C locals' homes are frame 336 (in) / 432 (out) *)
Definition en_cslots (ZP S NF flush FK nout ao ai nin : Z) : list (Z * Z) :=
  [(8, ZP + 32); (304, shadow_of (ZP + 32)); (312, shadow_of (ZP + 8)); (424, nout); (264, S + 96);
   (320, shadow_of (S + 96)); (496, nin); (328, shadow_of ZP); (360, shadow_of (ZP + 24)); (272, ZP + 24);
   (280, ZP + 8); (376, S + 104); (368, shadow_of (S + 104)); (288, 0); (56, NF + 32); (384, S + 16); (256, ZP + 40);
   (296, S + 48); (392, S + 40); (344, ZP + 96); (224, ZP + 48); (144, S + 148); (136, S + 152); (128, S + 144);
   (208, S + 156); (400, S + 168); (80, S + 1384); (96, S + 160); (192, S + 128); (184, S + 120); (176, S + 136);
   (88, S + 808); (32, S + 680); (120, S + 140); (440, -16180); (216, S + 116); (200, S + 112); (152, S + 76);
   (48, S + 80); (40, S + 88); (248, S + 72); (104, S + 24); (232, flush); (168, flush - 5); (352, S + 12);
   (24, S + 68); (72, S); (16, S + 32); (240, S + 7164); (160, S + 7160); (64, S + 7168); (336, ai); (432, ao);
   (416, FK); (408, S + 8); (448, shadow_of (S + 8)); (456, S + 28); (464, S + 108); (480, S + 56)].

(** the same list in the forms the walk leaves (shadows as divisions, flush - 5 as its 32-bit wrap) *)
Definition en_craw (ZP S NF flush FK nout ao ai nin : Z) : list (Z * Z) :=
  [(8, ZP + 32); (304, (ZP + 32) / 2 ^ 3 + 2147450880); (312, (ZP + 8) / 2 ^ 3 + 2147450880); (424, nout);
   (264, S + 96); (320, (S + 96) / 2 ^ 3 + 2147450880); (496, nin); (328, ZP / 2 ^ 3 + 2147450880);
   (360, (ZP + 24) / 2 ^ 3 + 2147450880); (272, ZP + 24);
   (280, ZP + 8); (376, S + 104); (368, (S + 104) / 2 ^ 3 + 2147450880); (288, 0); (56, NF + 32); (384, S + 16);
   (256, ZP + 40);
   (296, S + 48); (392, S + 40); (344, ZP + 96); (224, ZP + 48); (144, S + 148); (136, S + 152); (128, S + 144);
   (208, S + 156); (400, S + 168); (80, S + 1384); (96, S + 160); (192, S + 128); (184, S + 120); (176, S + 136);
   (88, S + 808); (32, S + 680); (120, S + 140); (440, -16180); (216, S + 116); (200, S + 112); (152, S + 76);
   (48, S + 80); (40, S + 88); (248, S + 72); (104, S + 24); (232, flush); (168, szwrap 32 (flush + -5));
   (352, S + 12);
   (24, S + 68); (72, S); (16, S + 32); (240, S + 7164); (160, S + 7160); (64, S + 7168); (336, ai); (432, ao);
   (416, FK); (408, S + 8); (448, (S + 8) / 2 ^ 3 + 2147450880); (456, S + 28); (464, S + 108); (480, S + 56)].

Lemma en_craw_cslots : forall ZP S NF flush FK nout ao ai nin, 0 <= flush <= 6 ->
  en_craw ZP S NF flush FK nout ao ai nin = en_cslots ZP S NF flush FK nout ao ai nin.
Proof.
  intros ZP S NF flush FK nout ao ai nin Hf. unfold en_craw, en_cslots. rewrite !shadow_of_div.
  rewrite szwrap32_small by lia. replace (flush + -5) with (flush - 5) by lia. reflexivity.
Qed.

(** a run of 8-byte stores at FA + offset, in the code's order, and what it leaves: every stored cell (the offsets
    pairwise 8 apart, checked by computation), the memory outside the offsets' range, the mapped addresses *)
Fixpoint wst8 (M : word -> option byte) (FA : Z) (l : list (Z * Z)) : word -> option byte :=
  match l with
  | [] => M
  | (o, x) :: t => wst8 (wbytes M (zw (FA + o)) (Z_to_le_bytes 8 x)) FA t
  end.
Definition ok8 (o : Z) (p : Z * Z) : bool :=
  ((fst p + 8 <=? o) || (o + 8 <=? fst p)) && (0 <=? fst p) && (fst p + 8 <=? 1024).
Fixpoint apart8 (l : list (Z * Z)) : bool :=
  match l with
  | [] => true
  | p :: t => (0 <=? fst p) && (fst p + 8 <=? 1024) && forallb (ok8 (fst p)) t && apart8 t
  end.
Definition inr8 (lo hi : Z) (p : Z * Z) : bool := (lo <=? fst p) && (fst p + 8 <=? hi).

Lemma wst8_keep : forall t M FA o x, cell s6a_segs M (FA + o) 8 x -> 0 <= FA -> FA + 1024 <= 2 ^ 64 -> 0 <= o ->
  o + 8 <= 1024 -> forallb (ok8 o) t = true -> cell s6a_segs (wst8 M FA t) (FA + o) 8 x.
Proof.
  induction t as [|[o' x'] t IH]; intros M FA o x Hc H0 H1 Ho1 Ho2 Hf; [exact Hc|].
  cbn [wst8 forallb] in *. apply andb_prop in Hf as [Hh Ht]. unfold ok8 in Hh. cbn [fst] in Hh.
  apply andb_prop in Hh as [Hh Hb]. apply andb_prop in Hh as [Ha Hl].
  apply Z.leb_le in Hb. apply Z.leb_le in Hl. apply orb_prop in Ha.
  apply IH; [| lia | lia | lia | lia | exact Ht].
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
  rewrite length_Z_to_le_bytes'. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
  destruct Ha as [Ha|Ha]; apply Z.leb_le in Ha; lia.
Qed.

Lemma wst8_cells : forall l M FA, 0 <= FA -> FA + 1024 <= 2 ^ 64 -> apart8 l = true ->
  Forall (fun p => cell s6a_segs (wst8 M FA l) (FA + fst p) 8 (snd p)) l.
Proof.
  induction l as [|[o x] t IH]; intros M FA H0 H1 Ha; [constructor|].
  cbn [apart8 fst] in Ha. apply andb_prop in Ha as [Ha At]. apply andb_prop in Ha as [Ha Hf].
  apply andb_prop in Ha as [Ha Hb]. apply Z.leb_le in Ha. apply Z.leb_le in Hb.
  constructor.
  - cbn [wst8 fst snd]. apply wst8_keep; [| lia | lia | lia | lia | exact Hf].
    apply cell_write_same; [lia | cbn; lia].
  - exact (IH _ FA H0 H1 At).
Qed.

Lemma wst8_agree : forall l M M' FA lo hi, agree_out [(FA + lo, hi - lo)] M M' -> 0 <= FA + lo -> FA + hi <= 2 ^ 64 ->
  forallb (inr8 lo hi) l = true -> agree_out [(FA + lo, hi - lo)] M (wst8 M' FA l).
Proof.
  induction l as [|[o x] t IH]; intros M M' FA lo hi Hag H0 H1 Hf; [exact Hag|].
  cbn [wst8 forallb] in *. apply andb_prop in Hf as [Hh Ht]. unfold inr8 in Hh. cbn [fst] in Hh.
  apply andb_prop in Hh as [Ha Hb]. apply Z.leb_le in Ha. apply Z.leb_le in Hb.
  apply IH; [| lia | lia | exact Ht].
  apply agree_out_wbytes; [exact Hag | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
  rewrite length_Z_to_le_bytes'. apply sub_franges_here; cbn; lia.
Qed.

Lemma wst8_grows : forall l M FA (x : word), M x <> None -> wst8 M FA l x <> None.
Proof.
  induction l as [|[o v] t IH]; intros M FA x Hx; [exact Hx|].
  cbn [wst8]. apply IH. apply wbytes_grows. exact Hx.
Qed.

Section En4.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S NF flush FK nout ao ai hold bits nin : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H18 : getr R 18 = zw ZP.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H23 : getr R 25 = zw NF.
  (* zlib 1.4 (                 ): flush in s6 (x22), state in a4 (x14), next_in in t2 (x7) (InflA_En2a's post) *)
  Hypothesis H21 : getr R 22 = zw flush.
  Hypothesis H10 : getr R 10 = zw FK.
  Hypothesis H5 : getr R 5 = zw nout.
  Hypothesis H11 : getr R 14 = zw S.
  Hypothesis H6 : getr R 6 = zw (shadow_of ZP).
  Hypothesis H17 : getr R 17 = zw (ZP + 8).
  Hypothesis H15 : getr R 15 = zw (ZP + 24).
  Hypothesis H16 : getr R 16 = zw (shadow_of (ZP + 24)).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw (shadow_of (S + 8)).
  Hypothesis H7n : getr R 7 = zw nin.
  Hypothesis HFA : 2 ^ 20 <= FA < 2 ^ 47.
  Hypothesis HZP : 0 < ZP /\ ZP + 112 <= 2 ^ 47.
  Hypothesis HS : 0 < S /\ S + 7176 <= 2 ^ 47.
  Hypothesis HNF : 0 <= NF < 2 ^ 47.
  Hypothesis Hfl : 0 <= flush <= 6.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hnout : 0 <= nout < 2 ^ 64.
  Hypothesis Hao : 0 <= ao < 2 ^ 31.
  Hypothesis Hai : 0 <= ai < 2 ^ 31.
  Hypothesis Hhold : 0 <= hold < 2 ^ 64.
  Hypothesis Hbits : 0 <= bits < 64.
  Hypothesis Hnin : 0 <= nin < 2 ^ 64.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 536 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 536 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 536.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C32 : cell s6a_segs M (ZP + 32) 4 ao.
  Hypothesis C8 : cell s6a_segs M (ZP + 8) 4 ai.
  Hypothesis C80 : cell s6a_segs M (S + 96) 8 hold.
  Hypothesis C88 : cell s6a_segs M (S + 104) 4 bits.
  Hypothesis WF : forall x : word, FA <= bv_unsigned x < FA + 536 -> M x <> None.
  Hypothesis Rf : rng RNG FA 536.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (* 1.4: the block's stores span frame [8, 504); frame 472 (BAD, part 2) lies inside and is not stored here *)
  Lemma ia_en4 :
    exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw en_C) M s6a_rom) (mkst R1 (zw pca_disp) M1 s6a_rom)
      /\ getr R1 7 = zw (S + 56) /\ getr R1 31 = zw (S + 108) /\ getr R1 28 = zw (S + 28)
      /\ getr R1 27 = zw ai /\ getr R1 20 = zw hold /\ getr R1 19 = zw bits /\ getr R1 29 = zw ao
      /\ (forall q, reg_in q [7; 11; 12; 19; 20; 22; 27; 28; 29; 31]%bv = false -> getr R1 q = getr R q)
      /\ agree_out [(FA + 8, 496)] M M1 /\ (forall x, M x <> None -> M1 x <> None)
      /\ (forall o c, In (o, c) (en_cslots ZP S NF flush FK nout ao ai nin) -> cell s6a_segs M1 (FA + o) 8 c)
      /\ (forall x, cell s6a_segs M (FA + 472) 8 x -> cell s6a_segs M1 (FA + 472) 8 x).
  Proof using H9 H18 H25 H23 H21 H10 H5 H11 H6 H17 H15 H16 H7 H22 H7n HFA HZP HS HNF Hfl HFK Hnout Hao Hai Hhold
              Hbits Hnin DZF DSF DZS AmF AmZ AmS ZZ ZS C32 C8 C80 C88 WF Rf Rz Rs Rzsh Rsh.
    rewrite shadow_of_div in H6, H16, H22. unfold SHB in H25.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DZF; hide DSF; hide DZS.
    unfold en_C, pca_disp. symex_pc_lit.
    (*     (         ): symexF cut by          's SymSplitF6a (symF_open = symexF with its six side assertions left
       open, then one sentence per assertion, last first) *)
    symF_open s6a_segs (CFG [] [] [] [(addr! (AddrA.f_inflate + 0x46c))] []) 140%nat [true; true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (21, ELit 2147450880); (25, EVar 34%nat); (22, EVar 35%nat);
       (10, EVar 36%nat); (5, EVar 37%nat); (14, EVar 38%nat);
       (6, EAdd (EShr (EVar 33%nat) 3) (ELit 2147450880)); (17, EAdd (EVar 33%nat) (ELit 8));
       (15, EAdd (EVar 33%nat) (ELit 24)); (16, EAdd (EShr (EAdd (EVar 33%nat) (ELit 24)) 3) (ELit 2147450880));
       (1, EAdd (EVar 38%nat) (ELit 8)); (30, EAdd (EShr (EAdd (EVar 38%nat) (ELit 8)) 3) (ELit 2147450880));
       (7, EVar 43%nat)]
      [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^47); (35%nat, 7); (36%nat, 2^63); (37%nat, 2^64);
       (38%nat, 2^47); (39%nat, 2^31); (40%nat, 2^31); (41%nat, 2^64); (42%nat, 64); (43%nat, 2^64)]
      NoRegions [FA; ZP; NF; flush; FK; nout; S; ao; ai; hold; bits; nin]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x270))) M s6a_rom) R1 HR Hfr Hms.
    6: symF_ob_acc.
    (* sok: 66 conjuncts,       sum 19.24 s, max 0.34 s; ranges from the last *)
    5: symF_cut_sok.
    68-70: symF_go.
    65-67: symF_go.
    62-64: symF_go.
    59-61: symF_go.
    56-58: symF_go.
    53-55: symF_go.
    50-52: symF_go.
    47-49: symF_go.
    44-46: symF_go.
    41-43: symF_go.
    38-40: symF_go.
    35-37: symF_go.
    32-34: symF_go.
    29-31: symF_go.
    26-28: symF_go.
    23-25: symF_go.
    19-22: symF_go.
    15-18: symF_go.
    11-14: symF_go.
    5-10: symF_go.
    4: symF_ob_fb.
    (* vb: 24 conjuncts,       sum 1.25 s, max 0.06 s; ranges from the last *)
    3: symF_cut_vb.
    4-26: symF_go.
    3: symF_go.
    2: symF_ob_pins.
    (* sc: 18 conjuncts,       sum 1.54 s, max 0.16 s; ranges from the last *)
    1: symF_cut_sc.
    5-18: symF_go.
    1-4: symF_go.
    (*     (2) (         ): the 15 goals after the run one sentence each (was: all: try sh_rd. all: try sh_sep. all: try side. all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).) *)
    15: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    14: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    13: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    12: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    11: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    10: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    9: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    8: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    7: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    6: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    5: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    4: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    3: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    2: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    1: (try sh_rd; try sh_sep; try side; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-EN4" G end.
    exists R1, (wst8 M FA (en_craw ZP S NF flush FK nout ao ai nin)).
    split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-EN4" T end; fail]|].
    split; [symex_reg HR (7%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (31%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (28%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (29%bv : reg) as A; rewrite A; rgv|].
    split; [fr_done Hfr|].
    clear HR Hfr Hinv Hms C32 C8 C80 C88 ZZ ZS WF Rf Rz Rs Rzsh Rsh AmF AmZ AmS DZF DSF DZS
          H9 H18 H25 H23 H21 H10 H5 H11 H6 H17 H15 H16 H7 H22 H7n.
    split.
    { apply (wst8_agree _ M M FA 8 504); [apply agree_out_refl | lia | lia | vm_compute; reflexivity]. }
    split; [intros x Hx; apply wst8_grows; exact Hx|].
    split.
    { pose proof (wst8_cells (en_craw ZP S NF flush FK nout ao ai nin) M FA ltac:(lia) ltac:(lia)
                    ltac:(vm_compute; reflexivity)) as W.
      rewrite (en_craw_cslots ZP S NF flush FK nout ao ai nin Hfl) in W at 1.
      rewrite Forall_forall in W. intros o c Hin. exact (W (o, c) Hin). }
    intros x Hc. apply wst8_keep; [exact Hc | lia | lia | lia | lia | vm_compute; reflexivity].
  Qed.
End En4.
End FXG.
