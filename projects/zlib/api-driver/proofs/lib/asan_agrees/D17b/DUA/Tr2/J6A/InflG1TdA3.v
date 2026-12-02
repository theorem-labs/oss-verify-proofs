(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1TdA3.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): TYPE and TYPEDO, part 3: itd_fx, the walk from +0x1044
   with (hold >> 1) & 3 = 1 and flush <> Z_TREES (                 ): last := hold & 1, frame 496 := next, the fixed
   tables (lencode, lenbits, distcode, distbits), mode := LEN_, to the dispatch.
   zlib 1.4 (pc-inflate           ; listing mmap-port/t1/mg-asan14-inflate.dis, inflate_fixed at         in
   pc-inflate/t1/g1/dis/infl-fixed.dis; shape of S6's both-image text                                 ): zlib 1.4 moved
   the fixed tables into the NEW function inflate_fixed(state), and the type-1 arm CALLS it. From itd_J (+0x1020; a1 =
   last's shadow, a5 = S from frame 72, InflG1TdA1.itd_skip / InflG1TdA5): last := hold & 1, frame 496 := next, type 1
   to +0x1d98: s6 := t4 (left), a0 := a5 (S), `jal` (ra = +0x1da4). The walk goes THROUGH the callee: `add sp,-16;
   sd ra,8(sp)` (the cell CSP - 8 of the callees' stack), the shadow base read through the .got slot and the variable
   (ShadowA.shbase_ok), lencode := lenfix (S + 120), lenbits := 9 (S + 136), distcode := distfix (S + 128), distbits := 5
   (S + 140), each after its ASan shadow test, `ld ra,8(sp); add sp,16; ret`. Back at +0x1da4: t5 := frame 448, mode's
   shadow, mode := LEN_ (frame 472 - 10) through ra := frame 408, a0 := frame 416 (FK), t4 := s6, t3 / t6 / t2 := frames
   456 / 464 / 480, flush (frame 232) <> Z_TREES: DROPBITS(3), the dispatch. So the final memory has the stack cell's
   store after next's, and ra / t5 / t3 / t6 / t2 / t4 / a0 / sp are written (their arm values stated). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (*            11-15 D17b/DUA/AddrAStr is not ported (                 ); unused here *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1TdA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)
(*      (         , from            's c5a13 acchook): TEXT-LOCAL fast path for symexF's access goals through the
   documented hook E1/SymEx2F.symexF_acc_hook0 (redefined #[local]: importers keep the engine's own fail). For an access
   at address a it tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs
   each arithmetic side goal first over an EMPTY context, then over the whole context. When it fails, symexF_acc's own
   search runs as before, so every access the engine closed is still closed. The engine is unchanged. *)
Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            let b := lazymatch P with ?v + _ => v | ?v => v end in
            lazymatch X with context [b] => idtac end;
            eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | accq_lia | accq_dlia]
        end
    | _ =>
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
    end
  end.
(*      (         , from            's c5a13 symexF_open): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word,
   except that its six assertions (Hsc, Hpins, Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch
   finishes in the same sentence. Goals after it: 1 sc, 2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. They are
   closed LAST FIRST with the branch tactics word for word, split per goal (obF_acc_pre + obF_acc_one = the acc branch;
   obF_sok_pre + obF_sok_one = the sok branch; obF_sc_pre + obF_sc_one = the sc branch). *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_sc_one := symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok_pre :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac obF_sok_one :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc_pre :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac obF_acc_one := try symexF_acc.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.

(* inflate_fixed's return point itd_FXR (+0x1da4) is defined in InflG1TdA1 *)

Section W.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP x hold bits have ret fl last CSP left FK : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hret : 0 <= ret < 2 ^ 64.
  Hypothesis Hfl : 0 <= fl <= 6.
  Hypothesis Hlast : 0 <= last < 2 ^ 31.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C344 : cell s6a_segs M (FA + 352) 8 (S + 12).
  Hypothesis C184 : cell s6a_segs M (FA + 120) 8 (S + 140).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 ret.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C232 : cell s6a_segs M (FA + 232) 8 fl.
  Hypothesis C12 : cell s6a_segs M (S + 12) 4 last.
  (* zlib 1.4: the reloads after inflate_fixed's return (InflCtx6a.ia_fslots), the callees' stack, the runtime cells *)
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C408 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C416 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C456 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C464 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hleft : 0 <= left < 2 ^ 64.
  Hypothesis HC : LayoutA.HIGHMEM_LO + 16 <= CSP.
  Hypothesis HC2 : CSP <= 2 ^ 47.
  Hypothesis DCS : CSP <= S \/ S + 7176 <= CSP - 16.
  Hypothesis DCF : CSP <= FA \/ FA + 640 <= CSP - 16.
  Hypothesis HSB : shbase_ok s6a_segs M.
  (* the state and the frame lie above the image, so the runtime cells' loads miss this walk's stores *)
  Hypothesis OS : AddrA.img_hi <= S.
  Hypothesis OF : AddrA.img_hi <= FA.
  Hypothesis WC : forall y : word, CSP - 8 <= bv_unsigned y < CSP -> M y <> None.
  Hypothesis WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis FpC : rng RNG (CSP - 16) 16.
  (*           (A07 rule,                  ;     approved form): the 11-15 literal image range `rng RNG 65536 <len>` (an
     11-15 image length, missed by retarget_r5 as it is no address) is written as the r2 image span *)
  Hypothesis FpI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).

  (*     (         ): the 11-15 pre (one 1.7-2.1 s u sentence) cut into three sentences pre_a / pre_b / pre_c, word for
     word *)
  Local Ltac pre_a :=
    (* the two runtime cells, in the executor's address form for a literal *)
    pose proof (shbase_cells s6a_segs M HSB) as (Hgot & Hvar);
    change (cell s6a_segs M (0 + AddrA.a___asan_memcpy_2) 8 AddrA.d___asan_shadow_memory_dynamic_address) in Hgot;
    change (cell s6a_segs M (0 + AddrA.d___asan_shadow_memory_dynamic_address) 8 2147450880) in Hvar;
    pose proof HC as HC'; unfold LayoutA.HIGHMEM_LO in HC';
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 12) ltac:(lia)) as R12;
    pose proof (ia_shadow_of_range (S + 120) ltac:(lia)) as R104;
    pose proof (ia_shadow_of_range (S + 128) ltac:(lia)) as R112;
    pose proof (ia_shadow_of_range (S + 136) ltac:(lia)) as R120;
    pose proof (ia_shadow_of_range (S + 140) ltac:(lia)) as R124;
    rewrite shadow_of_div in R24, R48, R8, R12, R104, R112, R120, R124;
    unfold SHB in R24, R48, R8, R12, R104, R112, R120, R124.
  Local Ltac pre_b :=
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    pose proof AmF as AmF2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmF2;
    assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (DZ48 : 0 <= (ZP + 48) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D12 : 0 <= (S + 12) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  Local Ltac pre_c :=
    (* the callee's four shadow bytes against the stack cell (the shadow lies below HIGHMEM_LO <= CSP - 16) *)
    assert (D120 : 0 <= (S + 120) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D128 : 0 <= (S + 128) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D136 : 0 <= (S + 136) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D140 : 0 <= (S + 140) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Local Ltac g19 := first [reflexivity | (f_equal; rewrite ?szwrap32_small by lia; lia)
                          | match goal with |- ?G => idtac "G19" G end; fail].
  Local Ltac g26 := first [reflexivity | (rewrite zalu_srl_small by lia; reflexivity)
                          | match goal with |- ?G => idtac "G26" G end; fail].
  Local Ltac gid := first [reflexivity | (f_equal; lia) | match goal with |- ?G => idtac "GID" G end; fail].

  (** (hold >> 1) & 3 = 1, flush <> Z_TREES: last := hold & 1, frame 496 := next, inflate_fixed(state) through the
      callees' stack, mode := LEN_, DROPBITS(3), the dispatch (zlib 1.4) *)
  Lemma itd_fx : getr R 11 = zw ((S + 12) / 2 ^ 3 + 2147450880) -> getr R 15 = zw S -> getr R 2 = zw CSP ->
    getr R 29 = zw left -> 3 <= bits -> hold mod 2 ^ 3 / 2 ^ 1 = 1 -> fl <> 6 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itd_J) M s6a_rom)
                 (mkst R' (zw ihd_D)
                    (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M
                       (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (FA + 496)) (Z_to_le_bytes 8 x))
                       (zw (CSP - 8)) (Z_to_le_bytes 8 itd_FXR))
                       (zw (S + 120)) (Z_to_le_bytes 8 IA_LENFIX)) (zw (S + 136)) (Z_to_le_bytes 4 9))
                       (zw (S + 128)) (Z_to_le_bytes 8 IA_DISTFIX)) (zw (S + 140)) (Z_to_le_bytes 4 5))
                       (zw (S + 8)) (Z_to_le_bytes 4 16199)) s6a_rom)
      /\ getr R' 19 = zw (bits - 3) /\ getr R' 20 = zw (hold / 2 ^ 3)
      /\ getr R' 1 = zw (S + 8) /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) /\ getr R' 10 = zw FK
      /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 29 = zw left /\ getr R' 2 = zw CSP
      /\ (forall q, reg_in q [1; 2; 7; 10; 11; 12; 13; 14; 19; 20; 22; 28; 29; 30; 31]%bv = false ->
                    getr R' q = getr R q).
  Proof.
    intros H11 H15 H2 H29 B3 Ht F6. pre_a. pre_b. pre_c. unfold itd_J, ihd_D, itd_FXR.
    (* bools: last's shadow; 1 < type no; type <> 0; inflate_fixed's four shadow tests no; mode's shadow; flush <> 6.
       reads: last's shadow byte; frame 352; the .got slot; the shadow base; four shadow bytes; frame 448; mode's
       shadow byte; frame 472; frame 408; frame 416 (FK); frame 232 (flush); frames 456 / 464 / 480. The callee's
       `ld ra,8(sp)` reads its own store. *)
    symexF_open s6a_segs itdP_C 160%nat [true; false; true; false; false; false; false; true; true]
      [RVal (ELit 0); RVal (EVar 33%nat);
       RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880);
       RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
       RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 16209); RVal (EVar 39%nat); RVal (EVar 41%nat);
       RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 48%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (26, EVar 35%nat); (19, EVar 36%nat); (20, EVar 37%nat);
       (11, EVar 40%nat); (15, EVar 45%nat); (29, EVar 46%nat); (2, EVar 47%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^64); (38%nat, 2^60);
       (39%nat, 2^48); (40%nat, 2^60); (41%nat, 2^63); (42%nat, 7); (43%nat, 2^48); (44%nat, 2^48); (45%nat, 2^48);
       (46%nat, 2^64); (47%nat, 2^48); (48%nat, 2^48)]
      NoRegions [FA; S + 12; 0; x; bits; hold; (S + 8) / 2 ^ 3 + 2147450880; S + 8; (S + 12) / 2 ^ 3 + 2147450880;
                 FK; fl; S + 28; S + 108; S; left; CSP; S + 56]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1020))) M s6a_rom) R' HR Hfr Hms.
    (*     (         ): the run's six assertions closed last first, per goal; goal counts measured (rounds as05 / as06):
       26 access goals (6-31), 20 stack-region goals (5-24), 53 side conditions (1-53, leaving 6 goals for sh_rd) *)
    6: obF_acc_pre.
    6-31: obF_acc_one.
    5: obF_sok_pre.
    24: obF_sok_one. 23: obF_sok_one. 22: obF_sok_one. 21: obF_sok_one. 20: obF_sok_one.
    19: obF_sok_one. 18: obF_sok_one. 17: obF_sok_one.
    5-16: obF_sok_one.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc_pre.
    44-53: obF_sc_one. 42-43: obF_sc_one. 40-41: obF_sc_one. 34-39: obF_sc_one. 32-33: obF_sc_one.
    30-31: obF_sc_one. 26-29: obF_sc_one. 24-25: obF_sc_one. 20-23: obF_sc_one. 18-19: obF_sc_one.
    14-17: obF_sc_one. 12-13: obF_sc_one. 1-11: obF_sc_one.
    4-6: try sh_rd. 1-3: try sh_rd.
    all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TDFX" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TDFX" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(g19)|].
    split; [rg HR (20%bv : reg) ltac:(g26)|].
    split; [rg HR (1%bv : reg) ltac:(gid)|].
    split; [rg HR (30%bv : reg) ltac:(gid)|].
    split; [rg HR (10%bv : reg) ltac:(gid)|].
    split; [rg HR (28%bv : reg) ltac:(gid)|].
    split; [rg HR (31%bv : reg) ltac:(gid)|].
    split; [rg HR (7%bv : reg) ltac:(gid)|].
    split; [rg HR (29%bv : reg) ltac:(gid)|].
    split; [rg HR (2%bv : reg) ltac:(gid)|].
    fr_done Hfr.
  Qed.

End W.
End FXG.
