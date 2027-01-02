(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*                            's D6A/FillWinF6aE replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the insert loop (f + 0x620: ins_h,
   prev[str & w_mask] and head[ins_h] each behind its shadow check; the twin of FillWin6uC.il_exit / il_step /
   il_loop) and the loop test (f + 0x758: back to f + 0x144, or out to f + 0x8ec; the twin of
   FillWin6uC.cond_run). *)
(* BOTH twin (                 ,           's        (A)                                       ; template: the ASan
   text, F/lead/tree D6A/FillWinF6aE.v         ; the both-only shape of the walks is        's 11-02 both text
                                                                      , DATA ONLY, through my generator
                                 every stop, register, direction and read below is read by me on the current both
   code,                                                   , fill_window = f_fill_window+0x0, l.97639-     ; my map
                        ): the insert loop and the loop test of the both fill_window, over Both/D6A/FillWin6aA (r5),
   FillWinF6aK, FillWinF6aC (fwk, fw_chain) and FillWinF6aD (ILREGSA).
   - the insert loop's head is f + 0x5d8 (t1 = insert; FillWinF6aD.ILREGSA); a pass is 75 instructions (76 on the
     way out) with 21 branches: insert = 0, UBSan's no-wrap / nonzero / alignment checks on window + str + 2,
     head + 2 h and prev + 2 (str & w_mask), and the shadow checks; 14 reads;
   - the loop test is f + 0x774: lookahead > 261 goes out to f + 0x914; else strm (UBSan: nonzero, 8-aligned) and
     avail_in behind their shadow bytes: avail_in <> 0 goes back to the loop head f + 0x14c, else out to f + 0x914.
   The pass registers are FillWin6aA.LREGSP (the template has LREGSB), and no slot of FWX is read (the template
   carries FWX m through). *)

(*               no 11-15 address literal is left in comments: the listing addresses (both-patched.dis e786d02d, which sits
   0xde8 above the       Both table in deflate.c's code) are written function + offset (                      ). *)
(*     SPEED (            , proof only;                    ): keep_arith before the whole-context lia (fwa_lia override, div_lia, 1 closer(s)); the 11-15 tactics stay the fallback. Statements unchanged. *)
(* SPEED HELPER EDITION, PROOF ONLY (         ,           , for the owner             ;            's        brief),
   over             's text of this path, md5                                  (generator                 of          ):
   (1) a text-local OPEN form of E1/SymEx2F.symexF (             's ASan     (2) form: its six side assertions
       closed by their own sentences, the branch tactics word for word) in run_il / run_lt; each run's elements one
       per sentence, last first, and the closer sweep one sentence per goal (the main mstepsF goal skipped);
   (2) il_post's il_finA one step per sentence (il_pre, il_s1 .. il_s19, word for word);
   (3) il_stepA's Qed cut at its case split: two ADDED Section lemmas il_stepA_brk / il_stepA_cont (each il_stepA's
       statement with the case as a premise; the owner's          ); il_stepA from the two;
   (4) `Proof using` pins on every Section lemma (            rule (b)), each list = the variables its proof uses.
   keep_arith and the 11-15 tactics stay. Every old closed name kernel-compared (           ) with this path's
   f5402587 text built side by side. *)
(* SPLIT HELPER (         ,           ;              /                    constants-in-the-main shape, for the 120 s
   FILE limit): the first block of FillWinF6aE, word for word, except that each moved Lemma is named <name>_h: il_exitA_h, il_stepA_brk_h.
   Its Definitions are identical copies (ILINV, il_nextA, LPI, ILR). FillWinF6aE keeps every old name as its own constant, each moved
   lemma proved by `exact` of its _h here. Everything after il_stepA_brk is left out. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWinF6aEa () := KReplay.lz_vm "#$&EC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A:FillWin6aA6LREGSP!t'n;!t'&F6aD7I!t,$A!w$25Logic2eq00C!vxx9ds_insert!zJ>Z01!tf83and00C8!tg[PropExec4getrK!z=D1!tq@!{K-!tq-4True01C9!trZ2E1:SymEx2Expr2zw!wMy<ds_lookahead!t{_8DSLayout8p_windowC56Stdlib6ZArith6BinInt1Z4lxor!vq@3!sb<3add!sC=div!sC=po!vbz=ds_hash_shift!wn}!t2$mask!}b:x00I!x0[4LibA5ExecF7mstepsF!#4~o6Segs6a8s6a_segs!}rfmkst!tpu7s6a_rom!#9h;4bool00!|:_9!~7%Tac6reg_in!#8&xC3fwkK!u>A2C!yb76eq_ind!#:n~A!t'~SC!voyK9fwf_factsC!|wf3rng!#4]<subC;!u<h7ShadowA9s!s-$_of!tD=mul!#>-|w_size!#9\g6p_prev!srkhead!#7_~sh!uqpstrm!x2<2l!#9zl6ZIface7arr_len!vAy8cs_inpu!#<%y7ds!vO%!wC_Z!wC&5zp!#7Vp9CalleeF6a<win_shad_rng!#7]+5Lists7ListDef6Forall02I!uD^6!#9v$8sidecond!#:l`!st+c_denot!#;`h3mkEC!#:Z:3app!#:w<list!#HH`!#=7,NoVals!#I=_!#97%Mem3fam!#6]}!#HE$!|S|!#5{|7ds!#7uc!yQ-F0'K!|,o1!#A{A1K!#Yq?5Instr;branch_!sx&!#O~h4expr!tn4!#Tk+!#Q6ked!#4@B1!#3Je9scs!#3K$!~<B2!y@i=!u2%_of_revK!#Vi;!#W+8!#U9$!#J$i7pins_ok!#K><prod!#OH]!yO70K!t<A!#6Ci8vb_goals!uS<3nat00!#@a=eK!sa@1!sEA2!#4ek;LmatchModel8wb_range!t+x2wb!u+yp!u+~l2pb!#3yi3vf!z=kf!z=&!sujrg!{4&!#5Gd6region!#3K]!#P^,6acc_in!u\_7!te%F7acc!#4<@list!#5R`!t:'8run_accs!#Uhx4fwCA!#7JiNoRead!y^j;entry!#mp$!#Fh;6length!w-g<symexF_sound!#AVe9sym!#o~%!#@]p!#LJf6s!v|$!#;v`!u_5!#M?f3run!#sN=N00C!#nP?;bv_unsigned!sPA5bv_eq!#`p78!#`p$_r!uGf7regs_ok!sqf6s_reg!|oj7changed!stjsr_pins!u\f5sr_id!vMginv!w?i4s_pc!snf9mem!#U]d!vF+_log!{JA4BvWf!#Ln9x!#F?j:!#km$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*               #[local], the     's        zify-flag        *)
Unset Lia Cache. Unset Nia Cache.
(*           SPEED HELPER (proof only), from              's ASan     (2) edition (D17b/DUA/Tr2/D6A/FillWinF6aE         ):
   text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are left open (first
   branch idtac) and closed by their own sentences (the branch tactics word for word) *)
Local Ltac fo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac fo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac fo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac fo_acc_pre := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac fo_sok_pre := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac fo_sok_one := try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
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
(*     speed (            , proof only;                    ): keep only the Z-arithmetic facts before a whole-context
   lia / Z.div_mod_to_equations (           's     form in the ASan r2 twins); the 11-15 tactics stay the fallback *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.fwa_lia ::=
  first [ (keep_arith; first [lia | Z.div_mod_to_equations; lia])
        | lia
        | Z.div_mod_to_equations; lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden ?P |- _ =>
            solve [ let H' := fresh "UH" in pose proof (H : P) as H'; first [lia | Z.div_mod_to_equations; lia] ] end ].
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Hypothesis Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis HFW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fw_pre OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK mem S sp p zp ds.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aK.FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p.
Hypothesis PV2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW S p zp ds sp mem.
Hypothesis HAM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FWAM S p zp ds sp.
(* both: UBSan's nonzero window and stream (the caller's TrApi6a.UBT) *)
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.

Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation ILEN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds))).
Local Abbreviation LF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges LF x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False.
Local Abbreviation RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP S sp).
Local Abbreviation ILREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aD.ILREGSA S p).
Local Abbreviation SHW_RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_ins_h := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_ins_h mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insert := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_insert mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updPV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_updPV mem S sp p zp ds ra regs0 ROM HFW HD2 ROM_local HLFimg).
Local Abbreviation RI_updHD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_updHD mem S sp p zp ds ra regs0 ROM HFW PV2 ROM_local HLFimg).

Local Ltac open_fw := open_fwpre HFW;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_slots H :=
  repeat match type of H with
         | ?A /\ ?B => let C := fresh "SL" in destruct H as [C H]; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in C
         end.
Local Ltac open_ri HRI :=
  let Hz := fresh "Hz" in let Hfs := fresh "Hfs" in let Hfl := fresh "Hfl" in
  let MF := fresh "MF" in let MS := fresh "MS" in let MW := fresh "MW" in let MP := fresh "MP" in
  let MH := fresh "MH" in let MZ := fresh "MZ" in
  pose proof HRI as (Hz & Hfs & Hfl & MF & MS & MW & MP & MH & MZ & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE
    in MF, MS, MW, MP, MH, MZ;
  let Hfl1 := fresh "Hfl1" in let Hfl2 := fresh "Hfl2" in destruct Hfl as [Hfl1 Hfl2];
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.fl_list1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.fl_list2 in Hfl1, Hfl2; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.slots] in Hfl1, Hfl2;
  open_slots Hfl1; open_slots Hfl2;
  let SH := fresh "SH" in pose proof (SHW_RI _ _ HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in SSS, SSZ;
  let AMS := fresh "AMS" in let AMW := fresh "AMW" in let AMP := fresh "AMP" in let AMH := fresh "AMH" in
  let AMZ := fresh "AMZ" in
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in AMS, AMW, AMP, AMH, AMZ.

Local Ltac regkeep Hfr := lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => rewrite (Hfr r eq_refl) end.

(* a read of a window / head / prev element through its cells fact *)
Local Ltac cells_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?f ?i =>
      match goal with
      | Hc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells sg m ?P ?st ?w ?N f |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a w (f i));
          [ replace a with (P + st * i)
              by (rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?Z.mod_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; lia);
            apply Hc; lia
          | symmetry; apply Z.mod_small; cbn -[OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb]; first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_range | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb_range] ]
      end
  end.

(* the register goals of a run's end: kept, or the run's value *)
Local Ltac reg_goal HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; first [reflexivity | f_equal; lia] ].

Local Ltac sz_close :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 ?a mod 2 ^ 64 <> 0 =>
      let E := fresh "E" in intros E; apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64_zero a ltac:(lia))) in E; lia
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 ?a mod 2 ^ 64 = 0 => apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64_zero a ltac:(lia))); lia
  | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 ?a mod 2 ^ 64] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 a) by lia; destruct (Z.ltb_spec a (2 ^ 31)); lia
  end.

(* a closer for a run's side goals only, never the main goal (FillWinF6aB's) *)
Local Ltac side_only tac := lazymatch goal with _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
(* both's UBSan checks (FillWinF6aB's): no wrap, nonzero, aligned; the comparisons' ifs split, then arithmetic *)
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
                        | Z.div_mod_to_equations; lia ]).

(** the insert loop's invariant (FillWin6uC.ILINV's) *)
Definition ILINV (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (str : Z) : Prop :=
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift s < 32 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask s = hs - 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s = ws - 1
  /\ 0 <= str /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s - str /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s
  /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s < 2 ^ 31 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s <= 2 * ws
  /\ (forall i, 0 <= i < 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) i < 256)
  /\ (forall i, 0 <= i < ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) i < 65536)
  /\ (forall i, 0 <= i < hs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) i < 65536).

(** one pass of the insert loop (FillWin6uC.il_next's) *)
Definition il_nextA (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (str : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state :=
  let h := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.update_hash s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (str + 2)) in
  let s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_ins_h s h in
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_prev s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s1) (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s1) h)) in
  let s3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_head s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s2) h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str)) in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_insert s3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s3 - 1).

(** insert = 0 at the loop's head: straight to the loop test (f + 0x774) *)
Lemma il_exitA_h : forall regs m s str,
  LREGSP regs -> ILREGSA regs s str -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s = 0 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LREGSP R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HFW.
  ltac2:(KReplay.run1z (kr_t_FillWinF6aEa ()) [] "#&IBp%1p%2p%3p%4p%5p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LQ!sp&8O1O1O1pB1!t^%3ng005TS1>g0062S1?p,1Sp,2spf3O3g007OS1@!s;%1pf4f2f1O5g008nS1AQ!s^$9HS1Bf3O1g00:hS1CO3f1Q!s\-6f4f3!s\$;FS1DQ1A!tf%;aS1Ef7g00<hS1FQ!um$=KS1G!u[$1!u^+HO1S1Ig00=iS1JO3S1KO2g00>ES1LQ1Bf5!uN$3Q!t''Q1Ef7Q!sy$Q!st&!sj$MO1Q!sg%NO2Q1Lg00?OS1O!sgG1!t`/PO1S1Q!st+R!st$f4!sj@1!tS&S!s]+T!tS'A2S1Up,1p!t+%V!slA!x`$W!sl+X!sl'B@Q!sl'g00B^S1Y!u#%2O1S1Z!s{A!uH$[!s{+\!s{'C<S1]g00CYS1^Q1]p,1S!v1'!z,$_O1O2S1`g00D6!s@'!vE&a!t+'!s6&bO2S1cO2!sM'!s%M1!s%F[!{D%!s$US1d!vB%e!vB>9!v:+f!v:'DSS1g!yRD4!s_+h!s_'F7S1i!s_,!wY:2!sb$S1jO1S1k!sl+l!sl$Q1]Q!wW4!vG+2!s+'!s8+!sp$mO1S1nO1S1o!u|42S1pQ1cO2S1qQ!v/'rO3O2!s$/g00GZS1sQ1=!s%$Dg00H4S1tg00IBS1up,3RNGg00J]S1vp,2fxf9!uN$;!xd41!xR:!u427O1S1wO1S1xO1S1y!x#/z!u>4!s=${!vJ&|f8g00KdS1}O5Q!t^'0!t^4!tF2!s5%!t&:~!t&%20f8Q1}O5O4!xi$!#69,0O3S21!y#00Q1NO2S2!x%%Of7!st$3Q16Q15O1S23Q1Ag00M>S24g00M^S25f0g00NkS26!w?$PFS27O3S28!s~,2f1O2S29Q1Ef;f1O2O3!#8+$i201rpB1120!x$%i211RpB0121O2f0!si,9Q1K!yi&B!tf,!u2-:Q!#6,%Q1Of8!sG9!#5X%7!sB7TO2Q!#5&3:Q!#4g$Z!s>5\O2Q!}A4:Q!}-&Q1g!tS;!|n%Q1i!sG,!sD-!|F$!{74!sj0;!u`/9!t36;!u`+8!sB7!u`8;!u`:;!u`:;!u`/!tS:!u`,9!u`3;!u`9Q!}j-Q1tQ!}`'!{{+=Q1|f<Q!|7220!s:&!{L%!{</!{2+;!{~$2:O3Q23Q!z\+!zS%?!zS/!zN/!zI7=!wF%!sq$!uh/>!w=+;!v+4>!w=:>!w=:>!w=:>!w=/<!w=6>!w=/<!w=3>!w=9g00PfQ1>Q1Bf=O1!s0$!sY'@!}/'f0O1O3i221z!v4$2f5Q1Cf9O6!sS,?!}\,CO1O3f<!#3y/@O3S2;!#76$QBS2<!sA,A!u>2A!#9\,x!#9L&2=!t'&!#9I52!#<I-2S2>Q1cO2O1S2?!t%>2Q1jO1!t-+@!t-@Q!t-'S2AO2S2B!t1+C!w'/!t-2mO1S2D!t1+E!t1&qO1S2F!wN%!{]DCQ1|fB!{]6B!{]CA!xq&!{Z5E!{ZF!wh/!uZ$Dg00R_S2G!s>,D!ur/D!ur-3!uj+H!uj&!#>E5k!wz,O1S2I!wr2EQ!xb$!x24EQ!wr$!w?1EQ!v|$!vtLGQ1|fF!vt6F!vtCE!vt<I!vtC!s@%f0Q!vb/F!uU2G!ve'a!v`&J!v`,2spQ1Y!zU-y!va1K!sr;GQ18!wY+L!sw&bO1S2M!sY>w!sY+N!x4<2D!tQ1O!sv>1!sy$!s{+P!s{&pO1S2Q!s^>n!sY+!#6c$Q1dO1S2S!sY>2Q1MO1S2T!sa+U!sa%2>O1S2V!ttAM!tt-W!tA&`O1S2X!tAAS!s^-Y!t>&BO1S2Z!zj/!t;2!s[/[!w-9!w'+!w%$\!#>a4!t%'HQ!}#$!|Z4I!|Z:I!|Z7I!|ZRKQ1|fJ!|Z6J!|ZCI!|Z<M!|ZI!|`+!u3/JO2Q!{q4JQ!{^$!{V4JQ!{C$!zv4JQ!z^$!zV4JQ!zC$!z;4JQ!yx$!yp4JQ!yX$!yP4JQ!y8$!y01JQ!xp$!xP7!sa-K!uA:K!uA:K!uA:K!uA:K!uA:K!uA:K!uA7K!uA9!sG,L!zi:M!zi:M!zi7M!ziROQ1|fN!zi6N!ziCM!zi<Q!zi[M!x6:N!x6:N!x6:N!x6:N!x6:N!x6:N!x67N!x6;!s_-O!u#:O!u#:O!u#:O!u#:O!u#:O!u#7O!u#7!sE,P!z5:Q!z5:Q!z57Q!z5RSQ1|fR!z56R!z5CQ!z5<U!z5[Q!wt:R!wt:R!wt:R!wt:R!wt:R!wt7R!wt9!s]-S!te:S!te:S!te:S!te:S!te7S!te5!sC,T!yY:U!yY:U!yY7U!yYRWQ1|fV!yY6V!yYCU!yY<Y!yY[U!wZ:V!wZ:V!wZ:V!wZ:V!wZ7V!wZ7!s[-W!tK:W!tK:W!tK:W!tK7W!tK3!sA,X!x}:Y!x}:Y!x}7Y!x}R[Q1|fZ!x}6Z!x}CY!x}<]!x}[Y!w@:Z!w@:Z!w@:Z!w@7Z!w@5!sY-[!t1:[!t1:[!t17[!t11!s?,\!xI:]!xI:]!xI7]!xIR_Q1|f^!xI6^!xIC]!xI<a!xI[]!v~:^!v~:^!v~7^!v~3!sW-_!so:_!so7_!so/!s=,`!wm:a!wm:a!wm7a!wmRcQ1|fb!wm6b!wmCa!wm<e!wm[a!vd:b!vd7b!vd1!sU-c!sU7c!sU,!s;,d!w9:e!w9:e!w97e!w9RgQ1|ff!w96f!w9Ce!w9<i!w9[e!vJ7f!vJ7g!vJ:h!vJ:h!vJ7h!vJ3!sW-i!so:i!so7i!so/!w9DkQ1|fj!w96j!w9Ci!w9<m!#k8Nk!uR:l!uR7l!uR1!sU-m!sU7m!sU,!v#DoQ1|fn!v#6n!v#Cm!v#<q!v#Oo!u87p!u8,g00T<!u'%p,3mem!#bA'p,1pp,2zpp,2dsp,3HFWp,2HFO9!#fT$U]S2]!uf'!$%/@_O1S2^!#\|%!s$+S2!s>$`g00VeS2a!slC!s%+1!#zo01Q2T!t&3!s$9S2bQ2`O2O3S2c!wA$]!#}o'WBS2dQ2`O1S2eQ2aQ2dQ2bO1Q2e!sW%f!sW/Q2a!#e/%G!tj7!tm%W!tP7gO2Q2gO3S2h!sw/!#mS4!#}M-!$$f3S2iO3S2j!tb0!$/M,X[S2kQ1ag00Y8!x0$!#oK$lO3S2m!uq2ZXS2n!sa%Q!sH%o!sH2[dS2p!sH'!s~&]0!s~-qO3S2r!s\2^SS2s!s\'AO3S2t!yQ%__S2uQ1Cg00`;!$6,$aSS2vg00c2S2w!t#'!t%$xO2S2y!s~/dPS2z!zZ$O1Q2x!{r'S2{!t,%e[S2|!vu-!vJ%}!tl$|!vJ2!ug&~!sC0!v+130!sC1!v#+qO3S31!sC1!uf032!sC$y!sF-!u-733!x51]Q1^!x~%cO2S34Q1dO2Q1]Q2aQ1^!s+$]!uO'2!#pH&O2!sU$Q34!s:/O3S35!t+5!uu,!t1%6!t17!vB0!t656!t637!t66!vh+!t6%8!t68!w5/!t658!t639!t67p!t60:!t69!x$-!t65:!t63;!t34s!t30<!t39!xp-!t35<!t33=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO!z<%cQ3O!#:GCtQ1|fs!#:G5s!#:GBr!}^$!#:G6v!#x~F!tl%DQ2fQ3N!tuDxQ1|fw!tu6w!tuCv!tu<z!tuG!tl%DQ2hQ3M!tuD|Q1|f{!tu6{!tuCz!tu<~!tuG!tl%DQ2jQ3L!tuCp+01AQ1|p+01@!t{5!s=,!t~>~!t~;p+01C!u%G!tx%DQ2mQ3K!u%GE!u%&D!u%9D!u%B!tg$!u+?G!u+G!t{%DQ2oQ3J!u+GI!u+&H!u+9H!u+FG!u+?K!u+G!t{%DQ2rQ3I!u+GM!u+&L!u+9L!u+FK!u+?O!u+G!t{%DQ2tQ3H!u+GQ!u+&P!u+9P!u+FO!u+?S!u+G!t{%DQ2{Q3G!u+GU!u+&T!u+9T!u+FS!u+?W!u+G!t{%DQ2}Q3F!u+GY!u+&X!u+9X!u+FW!u+?[!u+G!t{%DQ2~Q3E!u+G]!u+&\!u+9\!u+F[!u+?_!u+G!t{%DQ30Q3D!u+Ga!u+&`!u+9`!u+F_!u+?c!u+F!t{&DQ31Q3C!u+Ge!u+&d!u+9d!u+Fc!u+?g!u+G!t{%DQ32Q3B!u+Gi!u+&h!u+9h!u+Fg!u+?k!u+G!t{%DQ33Q3A!u+Gm!u+&l!u+9l!u+Fk!u+?o!u+G!t{%DQ35Q3@!u+F21!u+%20!u+8!s=&!u+Ao!u+>23!u+G!t{%DQ37Q3?!u+G5!u+&4!u+94!u+E23!u+?7!u+G!t{%DQ39Q3>!u+G9!u+&8!u+98!u+F7!u+?;!u+G!t{%DQ3;Q3=!u+G=!u+&<!u+9<!u+F;!u+?!$NMF!t{$g00g!s'$^S3Pg00hlS3QQ1up+02>g00j8S3R!sx$g00kB!#X&$k_S3SQ1>O1g00l?S3TO3S3Ug00mLS3Vg00nWS3W!u_$O1g0107S3X!s5,1US3Y!s5&Q2vQ2w!s3&O1O4g0133S3ZO4S3[O3S3\g014=g015KS3]g015kg016]S3^Q1CO1Q!s-&O4S3_Q3SQ3P!t4$7kS3`Q1>Q1CO!#p5$>g018ES3aQ3[!s\+2S3bQ3bO3eQ!up,!sG$_O4eg019OS3cQ3PQ3\O2O6g01:0S3d!sQ-g01;=S3e!sK$!tQ+O3S3fO4S3geQ3gg01;]!sG$!t3'?Q!vx%@Q3UQ3VQ!vO%>O1Q!vJ%!s0$Y!s0'!vE+>!vE%Q!v@%hO3Q3ff0O4Q!ta+?Q3hQ!tI%ieQ3ig01=1S3j!y;&!y8%AQ1KO2S3k!yh$CO1O3g01=LS3lp!#4q$J!z>%!s[%!sN%3a!u&&A!u&0?!u&+?!u&+?!u&/?!u&0m!wB,!{$$3lO2S3neQ3neg01=hQ3m!t3&eg01?6S3o!x'%?VS3pO2S3qg01@dS3rQ1>Q3pQ1I!xt,!wF$q!wF%sO3S3teQ3tQ1JQ3leQ3leg01AD!u?&B!u?0@!u?+@!u?+@!u?/@!u?-!t6$og01BSS3uQ1>O2S3vO1S3wO2S3xeQ3xQ3j!z@$Dg01C2S3yQ1C!t=,B!t=+B!t=+B!t=/BO1O1S3zg01CNS3{f0O6S3|O2Q2uQ3|Q1GQ2^O1S3}O2O2i231x!~K$3S3~!x&$!#4D$!tDI!t5%mS40Q3{O1!t:$41!t:%41!#h6$2!t,&42!t,VQ40Q!t'&O1S43!t0%4!t0&4!t025!t0[3O1S46!t'%7!t'&7Q!vA%!t''8!z3%49O2S4:O2!yu%DLS4;!t3,f0!#6-%3!tV/g01EjS4<!sN1S4=!t9&=!t90eQ3~eQ3jQ42Q4:!t5%GBS4>!u8,!t5<H`S4?!sN1S4@!t5&@!vM0eQ42!t5%5Q49Q1>Q4>!v8,!t09Q4?!sI1S4A!t'&A!t'35!t'%8Q3l!t'$;Q3z!s|;<!sB&S4B!su&B!v1248eQ1JO4!s$%!xV2g01J8S4C!}W&D!}W0!xi=!#3d&4DQ!|6$3S4E!tM&E!tM0!ym34CQ4DQ!{[,3S4F!s_&F!u}0!s_:3!sZ%G!sZ&G!sZG6!sZ%H!sZ&H!to13l!#=B$O2S4IeQ4Ieg01K!v/'C!v/0A!v/+A!v/+A!#3I-A!#4`/eQ3vQ3rQ3uQ1>Q3{Q3}!s=5!v&&Q2`!sB63!s=96!sp&wO3!s$&2S4JeQ4JQ1Jg01LR!#:;%!uw$!#68&MaS4KQ24O2O1S4LO4S4MeQ4MQ3cQ3o!s%$p!#6W$4NQ3uO2S4OQ4OQ3oQ!s7$p-0f0!sM+p-0f1g01Nm!#BO%3rQ1<!tp$LQ1]!#:\+J!va0H!va+H!va+H!va/H!va-f1O2f0O2O1f2O4O2i241yi251si261kn2001124000120125126i271ai281n!sD&7!sD$1124128!|P$7O2g01P8S4P!u1'!tw$E!tw0C!tw+C!tw+C!tw/C!#:<14OO1S4QO3S4ReQ4RQ3`g01QDS4!sB'TQ4Q!#AS$4Tg01QdQ1ug01S1S4UQ40Q46O1S4VQ3]Q3eQ24!s/$SQ24O1O3S4Wg01TLS4Xg01UZQ1{Q3sQ3wg01Vl!yw$!#DT$O2Q4LO5S4YO7S4ZQ!ta%[dQ4[g01WLp,2fxQ1uQ4UQ4VQ4WQ4X!sp%Q4Lp+02G!sp'Q3T!v-,E!v-+E!v-+E!v-/E!v-+Q1{!#H@%FQ1}g01X]Q3^Q1~O1S4\!{4$pg01YlS4]!{c%!s9$Q4]!#:P+!s9-3!s406!s40V!sc24VO1S4^!s<+!#F4'!sJ/0Q4^O1S4_O1S4`!sD3`O1S4a!s<3aO1S4b!s<3bO1S4c!s<3cO1S4d!s<3dO1S4e!s<3eO1S4f!s<3fO1S4g!s<3gO1S4h!s<3hO1S4i!s<3iO1S4j!s<3jO1S4k!s<3kO1S4l!s<3lO1S4m!s<3mO1S4n!s<3nO1S4o!s<3oO1S4p!s<3pO1S4q!s<3qO1S4r!s<3rO1S4s!s<3sO1S4t!s<3tO1S4u!s<3uO1S4v!s<3vO1S4w!s<3wO1S4xO1Q3SQ3pO1!#6\'!s$ZQ3Sg01[:S4yO1!t0$x!tA&!#8e0!$-8J!s%~!s%32!#`y$!s$~O1S4z!#;U<!sB83!s=96!s=9V!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=&w!~uE!s$AQ3SQ4K!#43%oQ4KQ4KO2!s6%!s>/OQ3pO2O1O9S4{Q3f!#@Y&`!#Cs$\FS4|Q4!#Xk%2S4}Q3rQ!s9,Q!s[$O4S4~!#?y%}g01]U!#>W+3]!#>Z%4Y!#Y['8Q4~O3dQ3`!#@,$O2S50g01^\S51Q16f0O!s,$1O!#_-'6f2O1f1f0!$>B%>g01_:S52f3f2O2Q!s/$1O2O3S5!#_%%!sN%Q52!%6H$!s/%0O2!sh&6f3O1!sA$!sV&S54Q5!sB'4O1!t$$!sB&g01_df2!tO%f0n20010!s#$12!s-%0i292b!#Ms$9i2:2b1!s2$:!s+$8S55Q!uR454pB1129!s+$:!s+$8S56f0Q1;Q1|Q1LQ1{O1S57Q!#^T%{!#^T&Q52!sK%!uO$Q1;Q57O2O3dO4i2;3H19pB212;f6f5f4f3f2g01`HS58Q4TQ4Q!s+$!#F70H!#F7/FO!#C/&!s0$Y!s0'!#C/'FO1!#[f+59f0O3i2<1l!uf$<f1Q4Zf0O6O!$/w/g01`fS5:Q59g01b1Q4!uV$;!xF%DQ2!wF$24Q!%;h$1c;g01dIQ3sg01eWO2Q5;O2O2Q27O3S5<!#dr2J!#dr4!tD%f`S5=!#L=%GQ59Q4{O4!#fh:H!#EN%G!#fh2!#_5$!u2$gj!u2&>O2O1g01i2S5?Q59!s_$g01j?!sG&@O3!#gA%O!#fM/!#hB/5:!wL&I!wL0G!wL+G!wL+G!wL/G!wL0AQ!vi0!v>5K!v>8Q!v9+HQ5A!v9@!$+q%2H!v9:AQ!v/%Q5?Q5A!sy&!ux9!#k:FJ!t=&I!#k:8I!#k:E!#Op$!#k:9L!#k:E!wg2K!wg0I!wg+I!wg+I!wg/I!wg0B!wgCM!wgBJQ5B!wg@K!vP&J!wg:B!wg/B!sy&!wg3!ug0L!ug0J!ug+J!ug+J!ug/J!ug0CQ5;f1!ug51E!#7V$!um&N!umBKQ5C!um@L!um&K!um11!um'C!um/C!sy&!um1!zNGN!t5&M!zN9M!zNFL!zN?P!zNF!w_+N!w_0L!w_+L!w_+L!w_/L!w_-Q5;f3!w\86!w\-Q!w\BN!tW&O!tW0M!tW+M!tW+M!tW/M!y80D!xF@O!w7&!%$H14!xF'D!xF/D!sP%!xF4!u[47!u[-R!u[BO!u[&P!u[0N!u[+N!u[+N!u[/N!u[0E!u[@P!u[&O!u[15!u['E!u[/!u'$O!u[1!zyGR!t3&Q!zy9Q!zyFP!zy?Tf1O2S5F!z|B!wP29!#By$F!wG>R!wG&S!wG0Q!wG+Q!wG+Q!wG/Q!wG0G!wG@S!v:&!%$718!wG'G!wG/G!sP%!wG2!u#-S!u#&T!u#0R!u#+R!u#+R!u#/R!u#0H!u#@T!u#&S!u#19!u#'H!u#/H!sP%!u#-!yFGV!t1&U!yF9U!yFFT!yF?X!#5AF!vq'U!vq&V!vq0T!vq+T!vq+T!vq/T!#5I-!vn?W!uc&!%#M1<!#|//W!tK0U!tK+U!tK+U!tK/U!x>0I!wX/I!t:%!wX0!tg9X!tg&W!sN$S5J!tj+=!w-$~O1S5K!sH,O4S5Lf0!#rB&!s{-!sa3!uM+X!uM0V!uM+V!uM+V!uM/V!uM0MQ4\!uM+M!vD&SQ4y!xg$!uRA!$BU%2!$BU1>Q!uG%!$BU&!y8%ef0O1Q5LQ55Q!#M9&20Q5K!#M1&~!#M1120!#M1+K!#M1%!#M&$!#4+&!%a_$~!#oS$kH!s4%O2dO3Q5KO3Q58Q1<Q5K!sS$!u99[!u9&!%#b$S5N!u<+@f0!s?,O4i2=1b!w\$=f1Q20f0O6!s{;Z!s{&Y!v61?!}0&!s=%O4g01kk!}}D\!ss&[!}}9[!}}FZO1O1S5O!~$;^!~$Af@Q3j!zI1!vE-!tV&!%'C/;!tV,!%YB$NO2S5P!t`,!%'P%S5Q!t`01EfB!#=p,!%'\5S5RO2S5S!$5c$jQ2;Q5S!tm$D!tB22JO2S5TQ2KO3S5U!sD3LO2S5VQ2MO3S5W!sD3!t~$XQ2OO3S5Y!sD3PO2S5ZQ2QO3S5[!sD3!to$\Q2SO3S5]!sD3UO2S5^Q2VO3S5_!sD3WO2S5`Q2XO3S5a!sD3YO2S5bQ2ZO3S5c!sA0[O2S5dQ2\O3S5eO2S5fO2S5gO2S5hO2S5iO2S5jO2S5kO2S5lO2S5m!si0HO2S5nQ2IO3S5oO2!tL3=O2S5pQ2?O3S5q!sD3@O2S5rQ2CO3S5s!sA0EO2S5tQ2FO3S5uO2S5vO2Q3jQ5mQ5o!s/$UQ5l!}e&!xi%[!%L:$1!#?P%f0!x6$!}6%p+02AQ5Tf8Q2J!#\r%25!s2$SQ23O1S5w!z~%O6!t+$WQ5k!t+3L!t+2M!t+/=Q5Vf8Q2L!t+-LQ!s|2YQ5j!s|3N!s|2O!s|/9Q5Xf8Q2N!s|-N!s|3[Q5i!s|3P!s|2Q!s|/5Q5Zf8Q2P!s|-P!s|3]Q5h!s|3R!s|2S!s|/1Q5\f8Q2R!s|-R!s|3_Q5g!s|3U!s|2V!s|-1mQ5^f8Q2U!s|-U!s|3aQ5f!s|3W!s|2X!s|/iQ5`f8Q2W!s|-W!s|3cQ5e!s|3Y!s|2Z!s|/eQ5bf8Q2Y!s|-Y!s|/!ss2[!ss2\!ss/dQ5df8Q2[!ss-[!ss-!$0e&!$0m'!t'2H!t'2I!t'/cQ5nf8Q2H!t'-H!t'0!ux$qQ5v!s~3=!s~2?!s~/_Q5pf8Q2=!s~-=!vv3sQ5u!s|3@!s|2C!s|/[Q5rf8Q2@!s|-@!vv>E!ss2F!ss/ZQ5tf8Q2E!ss-E!vv4Q2;e!t{$QQ5R!t-21!}i25!}i0MQ5Pf8Q1!}i-1!}i023Q28f:f1g01lEf1Q5wQ26Q50f0O5O2i2>2Hr!sv$>!s+$0!xP'i2?3HmspB212?!#@e$i2@4__rc!s4$@!sU$?i2A4Hinv!s4$Af1f0O2n211100001012!#i<%!sF$;i2B3Hf!t>%B!sSEC2H!%yl$C!sRC!s+$1!sL'0!sL-123000i2D1e!u-$Di2E5Hacc!uQ%Ei2F4Hac!uK%Fi2G4Hsok!s4$Gi2H3Hfb!s3$Hi2I3Hv!s3%Ii2J5Hpin!sk%Ji2K4Hsc0!s4$Ki2L3Hs!sx%Li2M3H1!$1H$Mi2N3H17!s3$N!uJBNi2O3H16!s3$O!sSBOi2P3H15!s3$P!sSBPi2Q3H14!s3$Q!sSBQi2R3H1!z2%R!w$7!sS-Ri2S3H1!#Bv$S!sSBSi2T3H1!#o+$T!sSBTi2U3H1!s3%U!sSBUi2V2H9!s2$V!sRBVi2W2H!wf%W!sRBWi2X2H!x,%X!sRBXi2Y2H!x+%Y!sRBYi2Z2H!x'%Z!sRBZi2[2H!x&%[!sRB[i2\2H!x%%\!sRB\i2]2H!x$%]!sRB]i2^2H!x#%^!sRB^i2_2H!s2%_!z&B_i2`1H!s1$`!sQ?212`i2a3P2!t~%ai2b3P2!sk%b!t3B`i2c3P!}H&c!sSEd2P!u`%di2e3P2!xm%ei2f3P2!xN%f!uz+0!sl;g3P2!xO%g!tAEh3P2!xP%h!v|B`i2i3P2!xQ%i!t$Ej3P1!{~%j!sSEk2P!sR%k!tTEl2P!vp%l!sREm2P!w~%m!sRC!vvC!sf?!y;%n2I6!s2$ni2o2_!ys%oi2p3I!#4U%p!tSC!s+$n!t9Eq3Hz!sY%qi2r2HI!s2$ri2s2HL!s2$si2t3st!#;F$t!s+$5i2u1m!s1$ui2v4regs!s4$vo").
Qed.

(* the pins at the insert loop's head: LREGSP's and ILREGSA's (EVar 41 insert, 42 str, 46 lookahead, 44 hash_shift,
   45 hash_mask) *)
Definition LPI : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LPP ++
  [(6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)));
   (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 45);
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5932)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880))].

(* one pass's reads (as on ASan): ins_h's shadow, window[str + 2]'s, ins_h, window[str + 2], head's field shadow, head,
   head[h]'s shadow, prev's field shadow, head[h], w_mask's shadow, prev, w_mask, prev[str & w_mask]'s shadow,
   insert's shadow (head[h]'s second shadow load takes no entry) *)
Definition ILR : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 0%nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2)));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 48);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 47); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)].

Local Ltac run_il s str X dirs :=
  let pins := eval vm_compute in LPI in
  let rdv := eval vm_compute in ILR in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 80%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537); (43%nat, 2 ^ 31);
       (44%nat, 32); (45%nat, 65536); (46%nat, 65537); (47%nat, 65536); (48%nat, 65536)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s; str; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask s;
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X] NoVals
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) F0'
      RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms; lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_il m s HRI HK HL HI HIV :=
  open_fw;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  let UWIN1 := fresh "UWIN1" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_win1 _ _ HUBT) as UWIN1;
  pose proof HL as (((P2 & P8 & P9 & P19 & P23 & P24 & P25 & P26 & P27) & P1) & P18 & P20 & P22);
  pose proof HI as (I6 & I12 & I14 & I13 & I17 & I15 & I16 & I5 & I21);
  pose proof HIV as (Vsh & Vhm & Vwm & Vstr & Vins & Vins0 & Vih & Vlook & Vsl & Hwb & Hpb & Hhb);
  open_ri HRI;
  lazymatch goal with Hz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C120 := fresh "C120" in let C88 := fresh "C88" in let C112 := fresh "C112" in let C5932 := fresh "C5932" in
    let C128 := fresh "C128" in
    cellS Hz dsl_head C120; cellS Hz dsl_w_mask C88; cellS Hz dsl_prev C112; cellS Hz dsl_insert C5932;
    cellS Hz dsl_ins_h C128;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in C120, C88, C112, C5932, C128;
    let Hwin := fresh "Hwin" in let Hhead := fresh "Hhead" in
    pose proof Hz as (_ & Hwin & Hprev & Hhead & _);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_windowA in Hwin; rewrite Kwl in Hwin; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_prevA in Hprev; rewrite Kpl in Hprev;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_headA in Hhead; rewrite Khl in Hhead;
    assert (Hcw : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m W 1 1 (2 * ws) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s)));
    [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin); intros i Hi; symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_get; [|rewrite Kwl; exact Hi];
      intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj | ];
    assert (Hch : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m HD 2 2 hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)));
    [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hhead); intros i Hi; symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb_get; [|rewrite Khl; exact Hi];
      intros j Hj; apply Hhb; rewrite <- Khl; exact Hj | ];
    clear Hwin
  end;
  apart 1%nat 3%nat; apart 1%nat 4%nat; apart 3%nat 4%nat.

(* the pass touches no frame slot: drop the frame's facts before the walk *)
Local Ltac il_trim :=
  repeat match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + _)) _ = _ |- _ => clear H end.

(* lia through the shadow divisions, with the facts that carry a division of their own set aside *)
Local Ltac div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
             repeat match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden in H end;
             Z.div_mod_to_equations; lia) ].

(* a side goal of the pass, without fwa_lia's per-disjunction retries *)
Local Ltac il_close :=
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | (keep_arith; first [lia | Z.div_mod_to_equations; lia]) | fam_bounds | sh_rd | symex_read_auto | symex_sok_auto | symex_store_auto | zcond_close | cells_rd
        | rewrite ?Z.mod_small by lia; first [cells_rd | sh_rd]
        | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia ].

(* lia with at most one of the hidden disjunctions (a separation needs one; all of them at once is 2^k cases) *)
Local Ltac hlia := first [ lia | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden ?P |- _ => solve [pose proof (H : P); lia] end ].

(* a pass's end (FillWin6uC.il_fin's): the four stores (ins_h, prev[Y], head[X], insert) as il_nextA's four updates *)
Local Ltac il_finA s str X Y s1 s2 s3 :=
  lazymatch goal with
  | HRI : RI ?m s, HK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL _ s,
    Hprev : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)), Hhd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)),
    Hhb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) i < 65536, Hpb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) i < 65536,
    Kpl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) = _, Khl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) = _,
    HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|];
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.Z_to_le_bytes_eqm 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.Z_to_le_bytes_eqm 2 str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str))
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s + -1)) by lia;
    let HRI1 := fresh "HRI1" in let HK1 := fresh "HK1" in
    pose proof (RI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1;
    let Hp1 := fresh "Hp1" in
    assert (Hp1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)))
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia); exact Hprev);
    let Hp2 := fresh "Hp2" in
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ PV 2 2 ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)) Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X) Hp1
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
    replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia;
    let HRI2 := fresh "HRI2" in let HK2 := fresh "HK2" in
    assert (HRI2 : RI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                         (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))) s2);
    [ eapply (RI_updPV _ _ s1 _ HRI1 HK1);
      [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try lia; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia]
      | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; exact Hx
      | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s1; dsred; exact Kpl
      | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
        subst Y; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_inb; rewrite Kpl;
        destruct (Z.eqb_spec (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s))),
                 (Z.leb_spec 0 (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s))), (Z.ltb_spec (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) ws);
          cbn [andb]; try reflexivity; lia ]
    | assert (HK2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds s2)
        by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_set_prev; [exact HK1 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s1; dsred; exact Kpl]);
      let Hh2 := fresh "Hh2" in
      assert (Hh2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                                     (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))) HD 2 2 hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)));
      [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia);
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia); exact Hhd
      | let Hh3 := fresh "Hh3" in
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ HD 2 2 hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)) X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str) Hh2
                      ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
        replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia;
        let HRI3 := fresh "HRI3" in let HK3 := fresh "HK3" in
        assert (HRI3 : RI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                                     (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X)))
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str))) s3);
        [ eapply (RI_updHD _ _ s2 _ HRI2 HK2);
          [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try lia; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia]
          | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; exact Hx
          | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s2 s1; dsred; exact Khl
          | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_inb; rewrite Khl;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | assert (HK3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds s3)
            by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_set_head; [exact HK2 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s2 s1; dsred; exact Khl]);
          replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s + -1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s3 - 1) by (subst s3 s2 s1; dsred; lia);
          split; [apply RI_insert; [exact HRI3 | exact HK3]|];
          split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_insert; exact HK3|];
          split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSC; repeat split; regkeep Hfr; assumption|];
          split;
          [ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aD.ILREGSA; subst s3 s2 s1; dsred; repeat split; reg_goal HR Hfr
          | split; [| fr_weak Hfr];
            unfold ILINV; subst s3 s2 s1; dsred;
            repeat match goal with |- _ /\ _ => split end; try lia;
            first
              [ assumption
              | let i := fresh "i" in let Hi := fresh "Hi" in
                intros i Hi; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set;
                destruct (_ && _);
                [ first [ apply Hhb; lia | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16_range str); lia ]
                | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] ] ] ] ]
  end.

(* the pass's hash, update_hash's value, and il_nextA's three intermediate states named *)
Local Ltac il_post s str :=
  apart 0%nat 1%nat; apart 0%nat 3%nat; apart 0%nat 4%nat; fwa_hide;
  set (F := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) in *;
  set (X := Z.land (Z.lxor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SLL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift s)) (F 0%nat (str + 2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask s)) in *;
  set (Y := Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) in *;
  lazymatch goal with Hwb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) i < 256, Kwl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) = _ |- _ =>
    let EX := fresh "EX" in
    assert (EX : X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.update_hash s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (str + 2)));
    [ subst X F; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam];
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.update_hash_sllw; try reflexivity; lia
    | unfold il_nextA; rewrite <- EX;
      set (s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_ins_h s X);
      set (s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_prev s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s1) (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s1) X)));
      set (s3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_head s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s2) X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str)));
      il_finA s str X Y s1 s2 s3 ]
  end.

(*           SPEED HELPER (proof only; the ASan     form of              's         ): il_post one step per sentence
   (il_pre, then il_finA's steps il_s1 .. il_s19 word for word; each binds the hypotheses it needs by type, as il_finA's
   lazymatch does; AU's il_finA has no FWX step, so no il_s16) *)
Local Ltac il_pre s str :=
  apart 0%nat 1%nat; apart 0%nat 3%nat; apart 0%nat 4%nat; fwa_hide;
  set (F := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) in *;
  set (X := Z.land (Z.lxor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SLL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift s)) (F 0%nat (str + 2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask s)) in *;
  set (Y := Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) in *;
  lazymatch goal with Hwb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) i < 256, Kwl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) = _ |- _ =>
    let EX := fresh "EX" in
    assert (EX : X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.update_hash s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (str + 2)));
    [ subst X F; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam];
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.update_hash_sllw; try reflexivity; lia
    | unfold il_nextA; rewrite <- EX;
      set (s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_ins_h s X);
      set (s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_prev s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s1) (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s1) X)));
      set (s3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_head s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s2) X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str)))
      ]
  end.
Local Ltac il_s1 s str X Y s1 s2 s3 :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ ?R, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|] end;
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.Z_to_le_bytes_eqm 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))
    by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.Z_to_le_bytes_eqm 2 str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str))
    by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s + -1)) by lia.
Local Ltac il_s2 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, HK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL _ s |- _ =>
    pose proof (RI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1 end.
Local Ltac il_s3 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, Hprev : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)) |- _ =>
    assert (Hp1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)))
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia); exact Hprev) end.
(*         il_s3 / il_s9a / il_s9b (1.7-1.8 s) in pieces: the assert, then MemRel.cells_write_other's apply with its six
   arithmetic premises one per sentence (`try (cbn; hlia)`, word for word), the cells premise by the same hypothesis *)
Local Ltac il_s3a s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, Hprev : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)) |- _ =>
    assert (Hp1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s))) end.
Local Ltac il_cwo := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes.
Local Ltac il_cwo_side := try (cbn; hlia).
Local Ltac il_s3x s :=
  lazymatch goal with HRI : RI ?m s, Hprev : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)) |- _ => exact Hprev end.
Local Ltac il_s9x s :=
  lazymatch goal with HRI : RI ?m s, Hhd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)) |- _ => exact Hhd end.
Local Ltac il_s4 s str X Y s1 s2 s3 Hp1 :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ PV 2 2 ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)) Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X) Hp1
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
  replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia.
Local Ltac il_s5 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (HRI2 : RI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                         (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))) s2) end.
Local Ltac il_s6 s str X Y s1 s2 s3 HRI1 HK1 := eapply (RI_updPV _ _ s1 _ HRI1 HK1).
Local Ltac il_s6a :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try lia; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia].
Local Ltac il_s6b := intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; exact Hx.
Local Ltac il_s6c s str X Y s1 s2 s3 :=
  lazymatch goal with Kpl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) = _ |- _ => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s1; dsred; exact Kpl end.
Local Ltac il_s6d s str X Y s1 s2 s3 Hp2 :=
  lazymatch goal with Kpl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) = _ |- _ =>
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
    subst Y; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_inb; rewrite Kpl;
    destruct (Z.eqb_spec (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s))),
             (Z.leb_spec 0 (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s))), (Z.ltb_spec (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) ws);
      cbn [andb]; try reflexivity; lia end.
Local Ltac il_s7 s str X Y s1 s2 s3 HK1 :=
  lazymatch goal with Kpl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) = _ |- _ =>
    assert (HK2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds s2)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_set_prev; [exact HK1 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s1; dsred; exact Kpl]) end.
Local Ltac il_s8 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (Hh2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                                   (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))) HD 2 2 hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s))) end.
Local Ltac il_s9a s str X Y s1 s2 s3 :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia).
Local Ltac il_s9b s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, Hhd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)) |- _ =>
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia); exact Hhd end.
Local Ltac il_s10 s str X Y s1 s2 s3 Hh2 :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ HD 2 2 hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)) X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str) Hh2
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
  replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia.
Local Ltac il_s11 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (HRI3 : RI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                                 (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X)))
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str))) s3) end.
Local Ltac il_s12 s str X Y s1 s2 s3 HRI2 HK2 := eapply (RI_updHD _ _ s2 _ HRI2 HK2).
Local Ltac il_s12c s str X Y s1 s2 s3 :=
  lazymatch goal with Khl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) = _ |- _ => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s2 s1; dsred; exact Khl end.
Local Ltac il_s12d s str X Y s1 s2 s3 Hh3 :=
  lazymatch goal with Khl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) = _ |- _ =>
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_inb; rewrite Khl;
    destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
      cbn [andb]; try reflexivity; lia end.
Local Ltac il_s13 s str X Y s1 s2 s3 HK2 :=
  lazymatch goal with Khl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) = _ |- _ =>
    assert (HK3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds s3)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_set_head; [exact HK2 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s2 s1; dsred; exact Khl]) end;
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s + -1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s3 - 1) by (subst s3 s2 s1; dsred; lia).
Local Ltac il_s14 HRI3 HK3 := split; [apply RI_insert; [exact HRI3 | exact HK3]|].
Local Ltac il_s15 HK3 := split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_insert; exact HK3|].
Local Ltac il_s17 :=
  lazymatch goal with Hfr : forall r : reg, _ |- _ =>
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSC; repeat split; regkeep Hfr; assumption|] end.
Local Ltac il_s18 s str X Y s1 s2 s3 :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aD.ILREGSA; subst s3 s2 s1; dsred; repeat split; reg_goal HR Hfr end.
Local Ltac il_s19 s str X Y s1 s2 s3 :=
  lazymatch goal with Hfr : forall r : reg, _,
    Hhb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) i < 65536, Hpb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) i < 65536 |- _ =>
    split; [| fr_weak Hfr];
    unfold ILINV; subst s3 s2 s1; dsred;
    repeat match goal with |- _ /\ _ => split end; try lia;
    first
      [ assumption
      | let i := fresh "i" in let Hi := fresh "Hi" in
        intros i Hi; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set;
        destruct (_ && _);
        [ first [ apply Hhb; lia | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16_range str); lia ]
        | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] end.


(** one pass of the insert loop: back to its head (f + 0x5d8) while lookahead + insert stays >= 3, else to the loop
    test (f + 0x774) *)
(*           SPEED HELPER (proof only; the ASan     form): il_stepA's Qed (2.19 s) cut at its case split: one Section
   lemma per case, each il_stepA's statement verbatim with the case as a premise and il_stepA's proof with the other
   case closed; il_stepA from the two *)
Lemma il_stepA_brk_h : forall regs m s str, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s - 1 < 3 ->
  RI m s -> CSTL s -> LREGSP regs -> ILREGSA regs s str -> ILINV s str ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s <> 0 -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s ->
  let s4 := il_nextA s str in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s4 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s4 <? 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s4 /\ CSTL s4 /\ LREGSP R /\ ILREGSA R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2 ROM_local.
  intros regs m s str R30P HRI HK HL HI HIV Hnz Hbig s4. open_il m s HRI HK HL HI HIV. il_trim.
  try clear Hfs. try clear MF. try clear MZ. try clear SSZ. try clear AMZ. try clear RTC. try clear TB.
  (* the hash as the run computes it, kept unfolded so lia sees one atom in the facts and the goals *)
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s) ltac:(lia)) as HXr.
  pose proof (pb_range (ds_head s) (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s))) as HhX.
  pose proof (land_mask_range str (ds_w_mask s) ltac:(lia)) as HY.
  clear HROM. fwa_hide.
  subst s4.
  replace (ds_lookahead (il_nextA s str) + ds_insert (il_nextA s str)) with (ds_lookahead s + ds_insert s - 1)
    by (unfold il_nextA; dsred; lia).
  destruct (Z.ltb_spec (ds_lookahead s + ds_insert s - 1) 3) as [Brk|Cont].
  - run_il s str (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s))
      [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
       false; false; false; false; false; false].
    (*           SPEED HELPER (proof only): the run's branches one element per sentence, last first, then the closer sweep one sentence per goal, the main mstepsF goal skipped (count        19 accesses, 17 stack-region goals, 45 side conditions, 31 goals) *)
    6: fo_acc_pre.
    24: try symexF_acc.
    23: try symexF_acc.
    22: try symexF_acc.
    21: try symexF_acc.
    20: try symexF_acc.
    19: try symexF_acc.
    18: try symexF_acc.
    17: try symexF_acc.
    16: try symexF_acc.
    15: try symexF_acc.
    14: try symexF_acc.
    13: try symexF_acc.
    12: try symexF_acc.
    11: try symexF_acc.
    10: try symexF_acc.
    9: try symexF_acc.
    8: try symexF_acc.
    7: try symexF_acc.
    6: try symexF_acc.
    5: fo_sok_pre.
    21: fo_sok_one.
    20: fo_sok_one.
    19: fo_sok_one.
    18: fo_sok_one.
    17: fo_sok_one.
    16: fo_sok_one.
    15: fo_sok_one.
    14: fo_sok_one.
    13: fo_sok_one.
    12: fo_sok_one.
    11: fo_sok_one.
    10: fo_sok_one.
    9: fo_sok_one.
    8: fo_sok_one.
    7: fo_sok_one.
    6: fo_sok_one.
    5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    45: symex_cbn; symex_auto.
    44: symex_cbn; symex_auto.
    43: symex_cbn; symex_auto.
    42: symex_cbn; symex_auto.
    41: symex_cbn; symex_auto.
    40: symex_cbn; symex_auto.
    39: symex_cbn; symex_auto.
    38: symex_cbn; symex_auto.
    37: symex_cbn; symex_auto.
    36: symex_cbn; symex_auto.
    35: symex_cbn; symex_auto.
    34: symex_cbn; symex_auto.
    33: symex_cbn; symex_auto.
    32: symex_cbn; symex_auto.
    31: symex_cbn; symex_auto.
    30: symex_cbn; symex_auto.
    29: symex_cbn; symex_auto.
    28: symex_cbn; symex_auto.
    27: symex_cbn; symex_auto.
    26: symex_cbn; symex_auto.
    25: symex_cbn; symex_auto.
    24: symex_cbn; symex_auto.
    23: symex_cbn; symex_auto.
    22: symex_cbn; symex_auto.
    21: symex_cbn; symex_auto.
    20: symex_cbn; symex_auto.
    19: symex_cbn; symex_auto.
    18: symex_cbn; symex_auto.
    17: symex_cbn; symex_auto.
    16: symex_cbn; symex_auto.
    15: symex_cbn; symex_auto.
    14: symex_cbn; symex_auto.
    13: symex_cbn; symex_auto.
    12: symex_cbn; symex_auto.
    11: symex_cbn; symex_auto.
    10: symex_cbn; symex_auto.
    9: symex_cbn; symex_auto.
    8: symex_cbn; symex_auto.
    7: symex_cbn; symex_auto.
    6: symex_cbn; symex_auto.
    5: symex_cbn; symex_auto.
    4: symex_cbn; symex_auto.
    3: symex_cbn; symex_auto.
    2: symex_cbn; symex_auto.
    1: symex_cbn; symex_auto.
    31: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    30: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    29: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    28: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    27: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    26: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    25: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    24: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    23: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    22: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    21: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    20: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    19: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    18: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    17: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    16: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    15: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    14: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    13: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    12: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    11: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    10: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    9: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    8: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    7: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    6: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    5: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    4: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    3: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    2: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    il_pre s str.
    il_s1 s str X Y s1 s2 s3.
    il_s2 s str X Y s1 s2 s3.
    il_s3a s str X Y s1 s2 s3.
    il_cwo. 7: il_cwo_side. 6: il_cwo_side. 5: il_cwo_side. 4: il_cwo_side. 3: il_cwo_side. 2: il_cwo_side. 1: il_s3x s.
    il_s4 s str X Y s1 s2 s3 Hp1.
    il_s5 s str X Y s1 s2 s3.
    il_s6 s str X Y s1 s2 s3 HRI1 HK1.
    il_s6a. il_s6b.
    il_s6c s str X Y s1 s2 s3.
    il_s6d s str X Y s1 s2 s3 Hp2.
    il_s7 s str X Y s1 s2 s3 HK1.
    il_s8 s str X Y s1 s2 s3.
    il_cwo. 7: il_cwo_side. 6: il_cwo_side. 5: il_cwo_side. 4: il_cwo_side. 3: il_cwo_side. 2: il_cwo_side.
    il_cwo. 7: il_cwo_side. 6: il_cwo_side. 5: il_cwo_side. 4: il_cwo_side. 3: il_cwo_side. 2: il_cwo_side. 1: il_s9x s.
    il_s10 s str X Y s1 s2 s3 Hh2.
    il_s11 s str X Y s1 s2 s3.
    il_s12 s str X Y s1 s2 s3 HRI2 HK2.
    il_s6a. il_s6b.
    il_s12c s str X Y s1 s2 s3.
    il_s12d s str X Y s1 s2 s3 Hh3.
    il_s13 s str X Y s1 s2 s3 HK2.
    il_s14 HRI3 HK3. il_s15 HK3.
    il_s17.
    split.
    il_s18 s str X Y s1 s2 s3.
    il_s19 s str X Y s1 s2 s3.
  - exfalso; clear - R30P Cont; lia.
Qed.

End Walk.
End FXG.
