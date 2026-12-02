(* E24b, IbA_LenLit1 (          ): what LEN does with a symbol that is not a length (infback.c [:496-510];         
   0xca4 the symbol's end): a literal (ROOM, then *put++ = length; the full window to out() first when left = 0),
   the end of the block (mode = TYPE), an invalid code (strm->msg, mode = BAD). Each to the dispatch, or to inf_leave
   when out() says stop. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_LenSym2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* the code points: out()'s return in ROOM *)
Definition ll_OR : Z := (addr! (AddrU.f_inflateBack + 0xdf0)).
Definition llD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition llO_C : cfg := CFG [] [] [ELit AddrU.f_ib_out] [AddrU.f_ib_out] [].
Definition llL_C : cfg := CFG [] [] [] [pcb_leave] [].

(** a literal with room left: the byte at put, left - 1, mode = LEN, to the dispatch *)
Lemma ll_lit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S W put left val : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 13 = zw 0 -> getr R 20 = zw left -> getr R 24 = zw (W + put) ->
  getr R 12 = zw val -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 < W -> 0 <= put -> W + put + 1 < 2 ^ 63 -> 0 < left < 2 ^ 31 -> 0 <= val < 256 ->
  (W + put + 1 <= FR \/ FR + 256 <= W + put) -> (W + put + 1 <= S \/ S + 7176 <= W + put) ->
  (S + 7176 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, W + put <= bv_unsigned x < W + put + 1 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_E) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (W + put)) (Z_to_le_bytes 1 val))
                                               (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6u_rom)
    /\ getr R' 24 = zw (W + put + 1) /\ getr R' 20 = zw (left - 1) /\ getr R' 11 = zw LEN
    /\ (forall q, reg_in q [11; 12; 20; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S W put left val H2 H26 H13 H19 H27 H12 H9 HFR HFRa HS HS2 HSa HW Hp HWp Hl Hv DWF DWS DSF Cbad WW WS.
  unfold ls_E, pcb_disp. symex_pc_lit. unfold BAD in Cbad.
  symex s6u_segs llD_C 20%nat [true; true; false] [RVal (ELit 16209); RVal (ELit 16200)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (13, ELit 0); (20, EVar 34%nat); (24, EVar 35%nat); (12, EVar 36%nat);
     (9, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 256)]
    NoRegions [FR; S; left; W + put; val] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc6c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT" G end.
  exists R'. split; [unfold LEN; exact Hms|].
  split; [symex_reg HR (24%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the end of the block: mode = TYPE, to the dispatch *)
Lemma ll_eob : forall (M : word -> option byte) (R : bvmap 5 word) (FR S op : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 13 = zw op ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 < op < 256 -> Z.land op 32 <> 0 -> (S + 7176 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (FR + 40) 8 TYPE ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_E) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) s6u_rom)
    /\ getr R' 11 = zw TYPE /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S op H2 H26 H13 HFR HFRa HS HS2 HSa Hop H32 DSF Ct WS.
  unfold ls_E, pcb_disp. symex_pc_lit. unfold TYPE in Ct |- *.
  symex s6u_segs llD_C 12%nat [false; true] [RVal (ELit 16191); RVal (ELit 16191)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (13, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256)]
    NoRegions [FR; S; op] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc6c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EOB" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** an invalid code: strm->msg = "invalid literal/length code", mode = BAD, to the dispatch *)
Lemma ll_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP op : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 13 = zw op ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 <> 0 ->
  (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  (S + 16 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_E) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_9))
                                               (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 11 = zw BAD /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP op H2 H26 H13 HFR HFRa HS HS2 HSa HZ HZa Hop H32 H64 HZF HZS HSF CZ Cbad WS WZ.
  unfold ls_E, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  symex s6u_segs llD_C 16%nat [false; false; true] [RVal (EVar 35%nat); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (13, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^63)]
    NoRegions [FR; S; op; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc6c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BAD" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** a literal with left = 0 (ROOM): whave = wsize, up to out(out_desc, window, wsize) (s4 = have) *)
Lemma ll_flush : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP W ws have : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw have -> getr R 20 = zw 0 -> getr R 13 = zw 0 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 -> 0 < W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> 0 <= have < 2 ^ 31 -> (S + 88 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (S + 72) 4 ws -> cell s6u_segs M (S + 88) 8 W ->
  cell s6u_segs M (FR + 80) 8 CP -> cell s6u_segs M (FR + 88) 8 AddrU.f_ib_out ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ls_E) M s6u_rom)
                (mkst R' (zw AddrU.f_ib_out) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw ll_OR
    /\ getr R' 20 = zw ws /\ getr R' 24 = zw W /\ getr R' 21 = zw have
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 20; 21; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP W ws have H2 H26 H10 H19 H13 HFR HFRa HS HSa HCP HW Hws Hh HSF Cws CW CCP Cout WS.
  unfold ls_E, ll_OR. symex_pc_lit.
  symex s6u_segs llO_C 20%nat [true; false] [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
                                             RVal (ELit AddrU.f_ib_out)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (10, EVar 34%nat); (20, ELit 0); (13, ELit 0)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 2^63)]
    NoRegions [FR; S; have; 0; ws; W; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xc6c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FLUSH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (24%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** out() said stop: ret = Z_BUF_ERROR, to inf_leave (a0 = have again) *)
Lemma ll_or_stop : forall (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 10 = zw 1 -> getr R 21 = zw have -> 0 <= have < 2 ^ 31 ->
  exists R', msteps s6u_segs (mkst R (zw ll_OR) M s6u_rom) (mkst R' (zw pcb_leave) M s6u_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 26 = zw (-5) /\ getr R' 10 = zw have
    /\ (forall q, reg_in q [10; 18; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R have H10 H20 Hh. unfold ll_OR, pcb_leave. symex_pc_lit.
  symex s6u_segs llL_C 10%nat [true] (@nil (option expr)) [(10, ELit 1); (21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0xdf0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** out() went on: the byte (state->length, reloaded) at the window's start, left = wsize - 1, mode = LEN *)
Lemma ll_or_go : forall (M : word -> option byte) (R : bvmap 5 word) (FR S W ws have val : Z),
  getr R 10 = zw 0 -> getr R 21 = zw have -> getr R 2 = zw FR -> getr R 19 = zw S -> getr R 24 = zw W ->
  getr R 20 = zw ws -> getr R 9 = zw 2 ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 < W -> W + 1 < 2 ^ 63 -> 0 < ws < 2 ^ 31 -> 0 <= have < 2 ^ 31 -> 0 <= val < 256 ->
  (W + 1 <= FR \/ FR + 256 <= W) -> (W + 1 <= S \/ S + 7176 <= W) -> (S + 7176 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (S + 108) 4 val -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, W <= bv_unsigned x < W + 1 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw ll_OR) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw W) (Z_to_le_bytes 1 val))
                                               (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6u_rom)
    /\ getr R' 10 = zw have /\ getr R' 24 = zw (W + 1) /\ getr R' 20 = zw (ws - 1) /\ getr R' 11 = zw LEN
    /\ (forall q, reg_in q [10; 11; 12; 20; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S W ws have val H10 H20 H2 H26 H27 H19 H9 HFR HFRa HS HS2 HSa HW HW1 Hws Hh Hv DWF DWS DSF Cv Cbad
    WW WS.
  unfold ll_OR, pcb_disp. symex_pc_lit. unfold BAD in Cbad.
  symex s6u_segs llD_C 20%nat [false; false] [RVal (EVar 37%nat); RVal (ELit 16209); RVal (ELit 16200)]
    [(10, ELit 0); (21, EVar 32%nat); (2, EVar 33%nat); (19, EVar 34%nat); (24, EVar 35%nat); (20, EVar 36%nat);
     (9, ELit 2)]
    [(32%nat, 2^31); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^31); (37%nat, 256)]
    NoRegions [have; FR; S; W; ws; val] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xdf0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ORGO" G end.
  exists R'. split; [unfold LEN; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ll_OR_ret : ret_ok (zw ll_OR).
Proof. unfold ll_OR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.
End FXG.
