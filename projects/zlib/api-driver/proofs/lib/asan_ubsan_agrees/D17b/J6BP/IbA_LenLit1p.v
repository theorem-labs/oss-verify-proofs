(*         (ZIB_P,           ): the P twin of           's                 on the plain dsl build: what LEN does with a
   symbol that is not a length (infback.c [:496-510]), from the symbol's end ls_E (+0xad8: a1 = op, s0 = val): a
   literal (+0xb58: s8 := 24; room left: *put++ = val, left - 1, mode := LEN (BAD - 9 off FR + 96)); the full window
   to out() first when left = 0 (+0xb60: left := wsize, put := window, whave := wsize, out(FR + 72's descriptor,
   window, wsize) through FR + 80, ra = ll_OR +0xb80); the end of the block (+0xb48: mode := TYPE off FR + 64); an
   invalid code (+0xba8: strm->msg := "invalid literal/length code" through go_bad +0x124, mode := BAD). Each to the
   dispatch (a0 = the mode read back), or, when out() says stop, to inf_leave (+0xf90: s0 = 0; +0xf14: s9 = -5).
   NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_LenSym2p.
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

(* the code points: out()'s return in ROOM *)
Definition ll_OR : Z := (addr! (AddrP.f_inflateBack + 0xb20)).
Definition llD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition llO_C : cfg := CFG [] [] [ELit AddrP.f_ib_out] [AddrP.f_ib_out] [].
Definition llL_C : cfg := CFG [] [] [] [pcb_leave] [].

(** a literal with room left: the byte at put, left - 1, mode = LEN, to the dispatch *)
Lemma ll_lit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S W put left val : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 11 = zw 0 -> getr R 20 = zw left -> getr R 26 = zw (W + put) ->
  getr R 8 = zw val ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 < W -> 0 <= put -> W + put + 1 < 2 ^ 63 -> 0 < left < 2 ^ 31 -> 0 <= val < 256 ->
  (W + put + 1 <= FR \/ FR + 240 <= W + put) -> (W + put + 1 <= S \/ S + 7176 <= W + put) ->
  (S + 7176 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, W + put <= bv_unsigned x < W + put + 1 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_E) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (W + put)) (Z_to_le_bytes 1 val))
                                               (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6p_rom)
    (* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0xa80, + 0xb00, + 0xb28 .. + 0xb44): no
       `s8 := 24` at 1.4 (s8 keeps state->lens), in this lemma and in ll_eob / ll_bad / ll_flush below *)
    /\ getr R' 26 = zw (W + put + 1) /\ getr R' 20 = zw (left - 1) /\ getr R' 10 = zw LEN
    /\ (forall q, reg_in q [10; 20; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S W put left val H2 H26 H11 H19 H27 H8 HFR HFRa HS HS2 HSa HW Hp HWp Hl Hv DWF DWS DSF Cbad WW WS.
  unfold ls_E, pcb_disp. symex_pc_lit. unfold BAD in Cbad.
  symex DPImg.psegs llD_C 20%nat [true; true] [RVal (ELit 16209); RVal (ELit 16200)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (11, ELit 0); (20, EVar 34%nat); (26, EVar 35%nat); (8, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 256)]
    NoRegions [FR; S; left; W + put; val] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa80))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT" G end.
  exists R'. split; [unfold LEN; exact Hms|].
  split; [regv HR (26%bv : reg)|]. split; [regv HR (20%bv : reg)|]. split; [regv HR (10%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the end of the block: mode = TYPE, to the dispatch *)
Lemma ll_eob : forall (M : word -> option byte) (R : bvmap 5 word) (FR S op : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 11 = zw op ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 < op < 256 -> Z.land op 32 <> 0 -> (S + 7176 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 64) 8 TYPE ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_E) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) s6p_rom)
    /\ getr R' 10 = zw TYPE /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S op H2 H26 H11 HFR HFRa HS HS2 HSa Hop H32 DSF Ct WS.
  unfold ls_E, pcb_disp. symex_pc_lit. unfold TYPE in Ct |- *.
  symex DPImg.psegs llD_C 12%nat [false; true] [RVal (ELit 16191); RVal (ELit 16191)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (11, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256)]
    NoRegions [FR; S; op] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa80))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EOB" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** an invalid code: strm->msg = "invalid literal/length code" (go_bad +0x124), mode = BAD, to the dispatch *)
Lemma ll_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP op : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 11 = zw op -> getr R 27 = zw ZP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 <> 0 ->
  (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  (S + 16 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_E) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_10))
                                               (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP op H2 H26 H11 H9 HFR HFRa HS HS2 HSa HZ HZa Hop H32 H64 HZF HZS HSF Cbad WS WZ.
  unfold ls_E, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  symex DPImg.psegs llD_C 20%nat [false; false; true] [RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (11, EVar 34%nat); (27, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^63)]
    NoRegions [FR; S; op; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa80))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BAD" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** a literal with left = 0 (ROOM): left := wsize, put := window, whave := wsize, up to out(out_desc, window, wsize)
    (ra = ll_OR) *)
Lemma ll_flush : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP W ws : Z),
  (* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0xb00 .. + 0xb1c: `lw s4,72(s3);
     ld s10,88(s3); sw s4,76(s3); ld a0,80(sp); mv a1,s10; mv a2,s4; jalr s1`): out()'s descriptor is at FR + 80
     (1.3.1: FR + 72) and out itself is in s1 (x9; 1.3.1: the frame cell FR + 80); a3 is not written *)
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 20 = zw 0 -> getr R 11 = zw 0 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 -> 0 < W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> (S + 88 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (S + 72) 4 ws -> cell DPImg.psegs M (S + 88) 8 W ->
  cell DPImg.psegs M (FR + 80) 8 CP -> getr R 9 = zw AddrP.f_ib_out ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw ls_E) M s6p_rom)
                (mkst R' (zw AddrP.f_ib_out) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw ll_OR
    /\ getr R' 20 = zw ws /\ getr R' 26 = zw W
    /\ (forall q, reg_in q [1; 10; 11; 12; 20; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP W ws H2 H26 H19 H11 HFR HFRa HS HSa HCP HW Hws HSF Cws CW CCP Hout WS.
  unfold ls_E, ll_OR. symex_pc_lit.
  symex DPImg.psegs llO_C 20%nat [true; false] [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (20, ELit 0); (11, ELit 0); (9, ELit AddrP.f_ib_out)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^63)]
    NoRegions [FR; S; ws; W; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa80))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FLUSH" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [regv HR (20%bv : reg)|]. split; [regv HR (26%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** out() said stop (a0 <> 0): s0 = 0, s9 = Z_BUF_ERROR, to inf_leave *)
Lemma ll_or_stop : forall (M : word -> option byte) (R : bvmap 5 word) (a : Z),
  getr R 10 = zw a -> 0 < a < 2 ^ 63 ->
  exists R', msteps DPImg.psegs (mkst R (zw ll_OR) M s6p_rom) (mkst R' (zw pcb_leave) M s6p_rom)
    /\ getr R' 8 = zw 0 /\ getr R' 25 = zw (-5)
    /\ (forall q, reg_in q [8; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R a H10 Ha. unfold ll_OR, pcb_leave. symex_pc_lit.
  symex DPImg.psegs llL_C 10%nat [true] (@nil (option expr)) [(10, EVar 32%nat)] [(32%nat, 2^63)]
    NoRegions [a] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xb20))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ORS" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** out() went on (a0 = 0): the byte (state->length, reloaded) at the window's start, left = wsize - 1,
    mode = LEN, to the dispatch *)
Lemma ll_or_go : forall (M : word -> option byte) (R : bvmap 5 word) (FR S W ws val : Z),
  getr R 10 = zw 0 -> getr R 2 = zw FR -> getr R 19 = zw S -> getr R 26 = zw W -> getr R 20 = zw ws ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 < W -> W + 1 < 2 ^ 63 -> 0 < ws < 2 ^ 31 -> 0 <= val < 256 ->
  (W + 1 <= FR \/ FR + 240 <= W) -> (W + 1 <= S \/ S + 7176 <= W) -> (S + 7176 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (S + 108) 4 val -> cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, W <= bv_unsigned x < W + 1 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw ll_OR) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw W) (Z_to_le_bytes 1 val))
                                               (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6p_rom)
    /\ getr R' 8 = zw val /\ getr R' 26 = zw (W + 1) /\ getr R' 20 = zw (ws - 1) /\ getr R' 10 = zw LEN
    /\ (forall q, reg_in q [8; 10; 20; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S W ws val H10 H2 H26 H27 H19 HFR HFRa HS HS2 HSa HW HW1 Hws Hv DWF DWS DSF Cv Cbad WW WS.
  unfold ll_OR, pcb_disp. symex_pc_lit. unfold BAD in Cbad.
  symex DPImg.psegs llD_C 20%nat [false] [RVal (EVar 37%nat); RVal (ELit 16209); RVal (ELit 16200)]
    [(10, ELit 0); (2, EVar 32%nat); (19, EVar 33%nat); (26, EVar 34%nat); (20, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^31); (37%nat, 256)]
    NoRegions [FR; S; W; ws; 0; val] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xb20))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ORGO" G end.
  exists R'. split; [unfold LEN; exact Hms|].
  split; [regv HR (8%bv : reg)|]. split; [regv HR (26%bv : reg)|]. split; [regv HR (20%bv : reg)|].
  split; [regv HR (10%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ll_OR_ret : ret_ok (zw ll_OR).
Proof. unfold ll_OR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.
End FXG.
