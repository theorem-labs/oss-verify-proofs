(*         (Part D, unit E, E16 raw deflate,           ): the two deflate() blocks a raw stream (wrap 0) takes that the
   zlib walk (Defl6u_2 .. Defl6u_5) does not, on the set-16 UBSan image:
   - [w0_blk]: status 42 with wrap 0. deflate+0x178 `lw a0,48(s0); beqz a0` goes to +0x540, which stores status 113 and
     jumps to +0xe5c (the block test): no zlib header and no flush (deflate.c: INIT_STATE && wrap == 0 -> BUSY_STATE).
   - [t30_blk0]: the FINISH test at +0x1018 with wrap 0. `blez` on wrap goes to +0x11f4 (Z_STREAM_END, no trailer), as
     Defl6u_4.t30_blk does for wrap -1. [t30_blkw] is t30_blk for any wrap in -1 .. 1, same conclusion. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2 Defl6u_3 Defl6u_4.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation frame_img := (Defl6u_1.frame_img ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6u_1.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_pc := (Defl6u_4.t30_pc flush).
Local Abbreviation t30_blk := (Defl6u_4.t30_blk ROM mem S p zp ds flush ra sp HF).

(* the walk kit, as in Defl6u_2 / Defl6u_4 *)
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.

(* ===== status 42 with wrap 0: +0x178 -> +0x540 (status := 113) -> +0xe5c ===== *)

Lemma w0_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> ds_wrap X = 0 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x174)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xe2c)) : word) M s6u_rom)
    /\ DI m1 M (set_status X 113) /\ HREGS R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hw. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_wrap C48. rewrite Hw in C48.
  run_gen HPINS 8%nat [true] [RVal (ELit 0)] NoBounds (@nil Z).
  lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes m (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
    pose proof (DI_st_status m1 m X v a HDI ltac:(lia)) as HDI2 end.
  ex2. split; [exact Hms|]. split; [exact HDI2|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

(* ===== the FINISH test with wrap 0: +0x1018 -> +0x11f4 (flush 4) or +0x1020 ===== *)

Lemma t30_blk0 : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush -> ds_wrap X = 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xfec)) : word) m s6u_rom) (mkst R (t30_pc X) m s6u_rom)
    /\ HREGS R
    /\ (flush = 4 -> 0 < ds_wrap X -> getr R 10 = zw S /\ getr R 11 = zw (cs_adler (ds_strm X) / 2 ^ 16) /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x11e0)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P11 Hw. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_wrap C48. rewrite Hw in C48.
  unfold Defl6u_4.t30_pc. rewrite Hw. cbn [Z.leb Z.compare].
  destruct (Z.eqb_spec flush 4) as [Ef|Ef]; cbn [negb].
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 8%nat
      [true; true] [RVal (ELit 0)] NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _ Hc; exfalso; lia | fr_weak Hfr].
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 4%nat
      [false] NoReads NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
Qed.

(** t30_blk for any wrap in -1 .. 1 (zlib before and after its trailer, and raw) *)
Lemma t30_blkw : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  -1 <= ds_wrap X <= 1 -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xfec)) : word) m s6u_rom) (mkst R (t30_pc X) m s6u_rom)
    /\ HREGS R
    /\ (flush = 4 -> 0 < ds_wrap X -> getr R 10 = zw S /\ getr R 11 = zw (cs_adler (ds_strm X) / 2 ^ 16) /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x11e0)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P11 Hw Ha.
  destruct (Z.eq_dec (ds_wrap X) 0) as [W0|W0].
  - exact (t30_blk0 regs m1 m X HDI HRG P10 P11 W0).
  - exact (t30_blk regs m1 m X HDI HRG P10 P11 ltac:(lia) Ha).
Qed.

End Walk.
End FXG.
