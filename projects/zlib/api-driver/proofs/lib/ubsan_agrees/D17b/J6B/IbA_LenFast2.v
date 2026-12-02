(*            (E24b, LEN's fast path, the machine's straight-line legs;          LEN, 0xa24-0xa98):
   - lf_pre_a / lf_pre_b: from LEN's entry (have >= 6, left >= 258) to inflate_fast's entry: strm's next_in / avail_in /
     next_out / avail_out and the state's hold / bits stored, whave = wsize - left when whave < wsize (lf_pre_b),
     a0 = strm, a1 = wsize (start), ra = the return at 0xa74;
   - lf_post: from that return to the dispatch: next_in / avail_in / next_out / avail_out / hold / bits read back,
     next stored in the frame, a1 = mode. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6.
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

(* inflate_fast's return address in LEN *)
Definition lf_A : Z := (addr! (AddrU.f_inflateBack + 0xa3c)).
Definition isFast_C : cfg := CFG [] [] [] [AddrU.f_inflate_fast] [].
Definition isDisp_C : cfg := CFG [] [] [] [pcb_disp] [].

(* the stores before the call *)
Definition lf_mem1 (M : word -> option byte) (ZP S nx have PUT left hold bits : Z) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw ZP) (Z_to_le_bytes 8 nx)) (zw (ZP + 8)) (Z_to_le_bytes 4 have))
                                (zw (ZP + 24)) (Z_to_le_bytes 8 PUT)) (zw (ZP + 32)) (Z_to_le_bytes 4 left))
                 (zw (S + 96)) (Z_to_le_bytes 8 hold)) (zw (S + 104)) (Z_to_le_bytes 4 bits).

(** whave >= wsize: no whave store *)
Lemma lf_pre_a : forall (M : word -> option byte) (R : bvmap 5 word) (FR have left PUT hold bits S nx wsize whave ZP : Z),
  getr R 2 = zw FR -> getr R 10 = zw have -> getr R 20 = zw left -> getr R 24 = zw PUT -> getr R 8 = zw hold ->
  getr R 25 = zw bits -> getr R 19 = zw S ->
  0 < FR < 2 ^ 63 -> 6 <= have < 2 ^ 31 -> 258 <= left < 2 ^ 31 -> 0 <= PUT < 2 ^ 63 -> 0 <= hold < 2 ^ 64 ->
  0 <= bits < 64 -> 0 < S < 2 ^ 63 -> 0 <= nx < 2 ^ 63 -> 0 <= wsize < 2 ^ 31 -> 0 <= whave < 2 ^ 31 ->
  0 < ZP < 2 ^ 63 -> wsize <= whave ->
  (ZP + 36 <= FR + 72 \/ FR + 152 <= ZP) -> (S + 108 <= FR + 72 \/ FR + 152 <= S + 72) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M (S + 72) 4 wsize -> cell s6u_segs M (S + 76) 4 whave ->
  cell s6u_segs M (FR + 72) 8 ZP ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm LEN)) M s6u_rom)
                (mkst R' (zw AddrU.f_inflate_fast) (lf_mem1 M ZP S nx have PUT left hold bits) s6u_rom)
    (* zlib 1.4 (                 ): the 1.4 code (+0xa00 .. +0xa38) has no whave test and no whave store; it loads the
       stream pointer once, into s2 (x18), and leaves s0 (hold) alone *)
    /\ getr R' 1 = zw lf_A /\ getr R' 10 = zw ZP /\ getr R' 18 = zw ZP /\ getr R' 11 = zw wsize
    /\ (forall q, reg_in q [1; 18; 10; 11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR have left PUT hold bits S nx wsize whave ZP H2 H10 H19 H27 H8 H24 H26 HFR Hhv Hlf HPUT Hh Hb HS Hnx
    Hws Hwh HZP Hge DZ DS Cnx Cws Cwh CZP MZ MS.
  change (pcb_arm LEN) with (addr! (AddrU.f_inflateBack + 0xa00)). symex_pc_lit.
  symex s6u_segs isFast_C 40%nat [false; false]
    [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 42%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (20, EVar 34%nat); (24, EVar 35%nat); (8, EVar 36%nat); (25, EVar 37%nat);
     (19, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 64); (38%nat, 2^63);
     (39%nat, 2^63); (40%nat, 2^31); (41%nat, 2^31); (42%nat, 2^63)]
    NoRegions [FR; have; left; PUT; hold; bits; S; nx; wsize; whave; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xa00))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** whave < wsize: at 1.3.1, whave = wsize - left first *)
(* zlib 1.4 (                 , STATEMENT EDIT; the board's        model change InfBack.back_fast): the 1.4 code has no
   whave test and no whave store on this path, so the memory is lf_pre_a's (no store to S + 76) and the run is the
   same; the two lemmas now differ only in their whave premise. Its citer J6B/IbA_LenFast (lf_pre_any) waits for the
   lead's lf_s (J6B/IbA_LenFast1) of round m15. *)
Lemma lf_pre_b : forall (M : word -> option byte) (R : bvmap 5 word) (FR have left PUT hold bits S nx wsize whave ZP : Z),
  getr R 2 = zw FR -> getr R 10 = zw have -> getr R 20 = zw left -> getr R 24 = zw PUT -> getr R 8 = zw hold ->
  getr R 25 = zw bits -> getr R 19 = zw S ->
  0 < FR < 2 ^ 63 -> 6 <= have < 2 ^ 31 -> 258 <= left < 2 ^ 31 -> 0 <= PUT < 2 ^ 63 -> 0 <= hold < 2 ^ 64 ->
  0 <= bits < 64 -> 0 < S < 2 ^ 63 -> 0 <= nx < 2 ^ 63 -> 0 <= wsize < 2 ^ 31 -> 0 <= whave < 2 ^ 31 ->
  0 < ZP < 2 ^ 63 -> whave < wsize -> left <= wsize ->
  (ZP + 36 <= FR + 72 \/ FR + 152 <= ZP) -> (S + 108 <= FR + 72 \/ FR + 152 <= S + 72) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M (S + 72) 4 wsize -> cell s6u_segs M (S + 76) 4 whave ->
  cell s6u_segs M (FR + 72) 8 ZP ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm LEN)) M s6u_rom)
                (mkst R' (zw AddrU.f_inflate_fast) (lf_mem1 M ZP S nx have PUT left hold bits) s6u_rom)
    /\ getr R' 1 = zw lf_A /\ getr R' 10 = zw ZP /\ getr R' 18 = zw ZP /\ getr R' 11 = zw wsize
    /\ (forall q, reg_in q [1; 18; 10; 11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR have left PUT hold bits S nx wsize whave ZP H2 H10 H19 H27 H8 H24 H26 HFR Hhv Hlf HPUT Hh Hb HS Hnx
    Hws Hwh HZP Hlt Hlw DZ DS Cnx Cws Cwh CZP MZ MS.
  change (pcb_arm LEN) with (addr! (AddrU.f_inflateBack + 0xa00)). symex_pc_lit.
  symex s6u_segs isFast_C 40%nat [false; false]
    [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 42%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (20, EVar 34%nat); (24, EVar 35%nat); (8, EVar 36%nat); (25, EVar 37%nat);
     (19, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 64); (38%nat, 2^63);
     (39%nat, 2^63); (40%nat, 2^31); (41%nat, 2^31); (42%nat, 2^63)]
    NoRegions [FR; have; left; PUT; hold; bits; S; nx; wsize; whave; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xa00))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** after inflate_fast: back to the dispatch *)
Lemma lf_post : forall (M : word -> option byte) (R : bvmap 5 word) (FR ZP S nxp have PUT left hold bits md : Z),
  getr R 2 = zw FR -> getr R 18 = zw ZP -> getr R 19 = zw S ->   (* zlib 1.4 (                 ): the stream pointer is in s2 *)
  0 < FR < 2 ^ 63 -> 0 < ZP < 2 ^ 63 -> 0 < S < 2 ^ 63 -> 0 <= nxp < 2 ^ 63 -> 0 <= have < 2 ^ 31 ->
  0 <= PUT < 2 ^ 63 -> 0 <= left < 2 ^ 31 -> 0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 0 <= md < 2 ^ 31 ->
  (S + 108 <= FR + 144 \/ FR + 152 <= S + 8) ->
  cell s6u_segs M ZP 8 nxp -> cell s6u_segs M (ZP + 8) 4 have -> cell s6u_segs M (ZP + 24) 8 PUT ->
  cell s6u_segs M (ZP + 32) 4 left -> cell s6u_segs M (S + 96) 8 hold -> cell s6u_segs M (S + 104) 4 bits ->
  cell s6u_segs M (S + 8) 4 md ->
  (forall x : word, FR <= bv_unsigned x < FR + 256 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw lf_A) M s6u_rom)
                (mkst R' (zw pcb_disp) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 nxp)) s6u_rom)
    /\ getr R' 8 = zw hold /\ getr R' 25 = zw bits /\ getr R' 10 = zw have /\ getr R' 24 = zw PUT
    /\ getr R' 20 = zw left /\ getr R' 11 = zw md
    /\ (forall q, reg_in q [8; 10; 11; 20; 25; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR ZP S nxp have PUT left hold bits md H2 H8 H26 HFR HZP HS Hnx Hhv HPUT Hlf Hh Hb Hmd DS
    C0 C8 C24 C32 C80 C88 Cmd MF.
  unfold lf_A, pcb_disp. symex_pc_lit.
  symex s6u_segs isDisp_C 40%nat (@nil bool)
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
     RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (18, EVar 33%nat); (19, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 2^31);
     (39%nat, 2^64); (40%nat, 64); (41%nat, 2^31)]
    NoRegions [FR; ZP; S; nxp; have; PUT; left; hold; bits; md] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0xa3c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
