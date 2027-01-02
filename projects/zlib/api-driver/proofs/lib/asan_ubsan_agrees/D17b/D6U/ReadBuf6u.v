(*         (Part D, unit E, E3,           ; SHARED-SITES row "read_buf contract (standalone)"): read_buf(strm, buf, size)
   on the dsl image (D6U, set 15) as a DI-level call kit for any frame with FR + 176 <= K (read_buf's 48 bytes and
   adler32's 128 below them), the FlushPend6u pattern. Blocks: [rb_a] (entry: the frame, len = min(avail_in, size),
   avail_in -= len, on to memcpy or to +0xd0 when len = 0), [rb_b] (+0x60: wrap 1 -> adler32, wrap not in {1, 2} ->
   +0xac), [rb_c] (+0x94: strm->adler := adler32's value), [rb_d] (+0xac: next_in += len, total_in += len), [rb_e]
   (+0xd0: the epilogue, a0 = len).
           (E14c,           ): and wrap 2. [rb_b] also takes `beq wrap, 2` (+0x78) to crc32 (+0x98: a0 := strm->adler,
   a1 := buf, a2 := len, ra := +0xa8), [rb_crc] is that call (Crc6u.crc32_run6u_rl from the DKH's rom_local6u,       
     ; crc32_z's 112 bytes below read_buf's 48), [rb_c2] the store at +0xa8 (strm->adler := crc32's value). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl AdlerModel DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  DeflBlkApi6u DeflKit6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflSlow6u_8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Crc6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ReadBuf6u () := KReplay.lz_vm "#$$AI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!uf=Z00C!tR[4D17b3D6U9DeflKit6u2DIC9!suZ2E16MemRel9!s7$_outK!v`;4list02!w$<4prod!xX/!sF81!t-B1C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!sC=add!z>>Z01C!tb15Logic3notI!s?72eq!u]>!z#'2!sb83and00!ww_7BitsLib2BR!y]e6Segs6u8s6u_segs!vE@!}8H1!{BpFd!xD=mulC!~&x>ds_lit_bufsize!uGpRZ!u&y9ds_window!t-y7ds_prev!t+}head!t+}strm!w@~_!y?`!t-@<ds_hash!t1%!#3?e6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!#<pe6mapped!tgh8dsl_SIZE!sth=p!u[$ing_buf!uaf5cells!#<0;3nat!#9c-!sE71!y4l6ZIface7arr_get!#9I|!vb/!u3wlen!ySip!#9@&!stg6p!#9-$!srjhea!|1aZ!#4h&z!#4hq6p!#9[$!tkg9zsl_input!#?cd!zF$BlkApi6u:zsl_outA6u!#@en6RZmisc!syo3CST!usr5rod!unq3GDo!~&s3arr!#43x8cs!yk&!#Gz:6of_natC!#LJ;length!tmy:cs_out_!#E<{<cs_avai!{h$!xuo<region_facts!#Kw<pow!#R;=t!#3@g6zp!#Ccc!sr'5zp_in!vGo5dsh_K!tk\3D6S@DeflSlow6_1_free6wf_lbs!tuo8apart_ijC4!wu&9micromega;ZifyClasses;rew_iff!zq$!#UD1Peano2lt!siB5mkrelI!#@z?0!yL34Znat5Nat2Z6inj_l!#ZS2!#WN+1!sb>9is_nonneg!zU<>pow_po!sN'!#Wy74True!ts5!sj+:pow!sf+!v'4:ZM!v6,!s_$!x'$!#_$-!#[n70K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#b9>!sF$1!t@A=!t@0C!y7<4fin!#E:_:FillWinMem5apar!#<>,5Lists7ListDef3nth!#5cd!#@m%_free:zr_!#:'$sK!#b];!#`1e4DS6uBds6u!#Gj&!sH%!t$j9!t$$!#Qwb!#P|%:in_frangesK!#4-L2!|6D5Psatz06!sOK2!tLN1!#54?3!sD@2!#54E8!sJF6!sJF5!#3wD2!#3wH3!spE3!t_F2!smE4!smF3!#lg8or!#:63!s@%5False!#lG`!zm&<disj!zo>!uD27!#M;iSlow6u_8B!#_c$!sJ%_out6u!vNF7!#pP76eq_!#6Ja!v3&?cell!tc-!v6E5!tDg!t>+_tra!#ak`!sy&@!sy,weake!#H,pin_Fd!#4>J5!sOK7C!#}v?;bv_unsigned!#HToRZ!#9Kj!#WP,in_GDo".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* stops: memcpy, adler32, crc32, the returns from memcpy (+0x60) and adler32 (+0x94), the shared tail (+0xac), the
   epilogue (+0xd0) and the UBSan trap (+0xf0) *)
Definition rbC : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [AddrU.f_memcpy; AddrU.f_adler32; AddrU.f_crc32; (addr! (AddrU.f_read_buf + 0x60)); (addr! (AddrU.f_read_buf + 0x94));
       (addr! (AddrU.f_read_buf + 0xac)); (addr! (AddrU.f_read_buf + 0xd0)); (addr! (AddrU.f_read_buf + 0xf0))] [].

(* the bytes read_buf moves: len = min(avail_in, size) *)
Definition rb_n (X : deflate_state) (size : Z) : Z :=
  if size <? cs_avail_in (ds_strm X) then size else cs_avail_in (ds_strm X).

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp K FR.
Hypothesis HK176 : FR + 176 <= K.
Hypothesis HFR0 : 0 < FR.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp K FR).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp K FR).

Let HL : ZRH6u K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac u64c :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia
                    | u64c ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

Definition rVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63)].

(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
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
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (rVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs rbC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := intros; first [apply Z.mod_pos_bound; lia | lia].
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (rVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs rbC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in let Zi := fresh "Zi" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & Zi & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UI := fresh "UI" in let HKF := fresh "HKF" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

Local Ltac di_frames HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_frames HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
          let H2 := fresh "HDI" in
          pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac frame_cells :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflBlkApi6u.cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* ------------------------------------------------------------------ *)
(* read_buf's saved registers and its register invariant              *)
(* ------------------------------------------------------------------ *)

Definition RBS (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6u_segs m (SP + -8) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6u_segs m (SP + -16) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6u_segs m (SP + -24) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6u_segs m (SP + -32) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6u_segs m (SP + -40) 8 (bv_unsigned (getr regs0 19)).

(* s0 = strm, s1 = len, s3 = buf, sp = SP - 48 *)
Definition RBREGS (R : bvmap 5 word) (buf len : Z) : Prop :=
  getr R 8 = zw strm /\ getr R 9 = zw len /\ getr R 19 = zw buf /\ getr R 2 = zw (SP - 48).

Definition RBPINS (buf len : Z) : list (Z * expr) :=
  [(8, EVar 34%nat); (9, ELit len); (19, ELit buf); (2, EAdd (EVar 33%nat) (ELit (-48)))].

(* ------------------------------------------------------------------ *)
(* entry: the frame, len, avail_in -= len, memcpy(buf, next_in, len) ret +0x60 (or +0xd0 when len = 0) *)
(* ------------------------------------------------------------------ *)

Lemma rb_a : forall regs m1 m X buf size,
  DI m1 m X -> getr regs 10 = zw strm -> getr regs 11 = zw buf -> getr regs 12 = zw size -> getr regs 2 = zw SP ->
  0 <= buf < 2 ^ 63 -> 0 <= size < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_n X size <= arr_len (cs_input (ds_strm X)) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom)
           (mkst R (if rb_n X size =? 0 then ((waddr! (AddrU.f_read_buf + 0xd0)) : word) else ((waddr! AddrU.f_memcpy) : word)) M s6u_rom)
    /\ DI m1 M (if rb_n X size =? 0 then X else set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - rb_n X size)))
    /\ RBS M regs /\ RBREGS R buf (rb_n X size)
    /\ (rb_n X size <> 0 ->
        getr R 18 = zw (rb_n X size) /\ getr R 10 = zw buf /\ getr R 11 = zw (INP + cs_next_in (ds_strm X))
        /\ getr R 12 = zw (rb_n X size) /\ getr R 1 = ((waddr! (AddrU.f_read_buf + 0x60)) : word))
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 12; 18; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf size HDI P10 P11 P12 P2 Hbuf Hsize Hai Hni Hnl. open_di HDI.
  zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n.
  pose proof (wf_ao _ HWF) as Wao. rewrite Ein in Hnl.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19.
  apartF 0%nat 6%nat A06.
  unfold rb_n in *.
  Local Ltac ra_run dirs buf size X :=
    run_gen [(10, EVar 34%nat); (2, EVar 33%nat); (11, EVar 35%nat); (12, EVar 36%nat)] 30%nat dirs
      [RVal (EVar 37); RVal (EVar 38)] [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63)]
      [buf; size; cs_avail_in (ds_strm X); INP + cs_next_in (ds_strm X)].
Local Ltac ra_run_open dirs buf size X :=
    run_gen_open [(10, EVar 34%nat); (2, EVar 33%nat); (11, EVar 35%nat); (12, EVar 36%nat)] 30%nat dirs
      [RVal (EVar 37); RVal (EVar 38)] [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63)]
      [buf; size; cs_avail_in (ds_strm X); INP + cs_next_in (ds_strm X)].
  (* len = 0: only the frame stores *)
  Local Ltac ra_fin0 HDI Hms HR Hfr :=
    clear_aparts;
    di_frames HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end);
    ex2; split; [exact Hms|]; split; [the_DI|];
    split; [unfold RBS; repeat split; frame_cells|];
    split; [unfold RBREGS; repeat split; reg1 HR Hfr|];
    split; [intros Hc; exfalso; lia | fr_weak Hfr].
  (* len <> 0: the frame stores, then avail_in -= len *)
  Local Ltac ra_fin1 HDI Hms HR Hfr X n :=
    rewrite ?DeflSlow6_2_free.le_bytes_sx32 in Hms; clear_aparts;
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?Mf _ (Z_to_le_bytes 4 ?v)) _) =>
      di_frames HDI Mf;
      lazymatch goal with H0 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ Mf X |- _ =>
        let Zf := fresh "Zf" in pose proof H0 as (_ & (_ & _ & _ & Zf & _) & _);
        let H1 := fresh "HDIa" in
        pose proof (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH _ Mf X (cset_avail_in (ds_strm X) v)
                      8 4%nat v H0
                      (zsl_upd_avail_in s6u_segs Mf strm zp S (ds_strm X) v Zf ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                      ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as H1
      end
    end;
    let A := fresh "A06" in apartF 0%nat 6%nat A;
    ex2; split; [exact Hms|]; split; [eapply DI_eqst; [the_DI | f_equal; f_equal; lia]|];
    split; [unfold RBS; repeat split; frame_cells|];
    split; [unfold RBREGS; repeat split; reg1 HR Hfr|];
    split; [intros _; repeat split; reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) size) as [T1|T1].
  - replace (if size <? cs_avail_in (ds_strm X) then size else cs_avail_in (ds_strm X)) with (cs_avail_in (ds_strm X)) in *
      by (destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); lia).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [T2|T2].
    + ra_run_open [false; false; true; true] buf size X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. ra_fin0 HDI Hms HR Hfr.
    + ra_run_open [false; false; true; false] buf size X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. ra_fin1 HDI Hms HR Hfr X (cs_avail_in (ds_strm X)).
  - replace (if size <? cs_avail_in (ds_strm X) then size else cs_avail_in (ds_strm X)) with size in *
      by (destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); lia).
    destruct (Z.eqb_spec size 0) as [T2|T2].
    + ra_run_open [false; false; false; true] buf size X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. ra_fin0 HDI Hms HR Hfr.
    + ra_run_open [false; false; false; false] buf size X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. ra_fin1 HDI Hms HR Hfr X size.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x60 (memcpy returned): wrap = 1 -> adler32(strm->adler, buf, len) ret +0x94; wrap = 2 -> crc32(strm->adler, buf,
   len) ret +0xa8 (E14c); wrap = 0 -> +0xac *)
(* ------------------------------------------------------------------ *)

Definition rbb_pc (X : deflate_state) : word :=
  if ds_wrap X =? 1 then ((waddr! AddrU.f_adler32) : word)
  else if ds_wrap X =? 2 then ((waddr! AddrU.f_crc32) : word)
  else ((waddr! (AddrU.f_read_buf + 0xac)) : word).

Lemma rb_b : forall regs m1 m X buf len,
  DI m1 m X -> RBREGS regs buf len -> getr regs 18 = zw len -> 0 <= ds_wrap X <= 2 ->
  0 <= buf < 2 ^ 63 -> 0 < len < 2 ^ 31 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R (rbb_pc X) m s6u_rom)
    /\ RBREGS R buf len /\ getr R 18 = zw len
    /\ (ds_wrap X = 1 ->
        getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw len
        /\ getr R 1 = ((waddr! (AddrU.f_read_buf + 0x94)) : word))
    /\ (ds_wrap X = 2 ->
        getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw len
        /\ getr R 1 = ((waddr! (AddrU.f_read_buf + 0xa8)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len HDI (P8 & P9 & P19 & P2) P18 Hw Hbuf Hlen Had. open_di HDI.
  zs_cell Zs (@zsl_state) C56. zs_cell Zs (@zsl_adler) C96. pose proof (ds6u_wrap _ _ _ _ Hsc) as C48.
  unfold rbb_pc.
  Local Ltac rbb_run dirs buf len X :=
    run_gen [(8, EVar 34%nat); (9, EVar 35%nat); (19, EVar 36%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (18, EVar 35%nat)]
      20%nat dirs [RVal (EVar 32); RVal (EVar 37); RVal (EVar 38)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 3); (38%nat, 2 ^ 64)]
      [len; buf; ds_wrap X; cs_adler (ds_strm X)].
Local Ltac rbb_run_open dirs buf len X :=
    run_gen_open [(8, EVar 34%nat); (9, EVar 35%nat); (19, EVar 36%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (18, EVar 35%nat)]
      20%nat dirs [RVal (EVar 32); RVal (EVar 37); RVal (EVar 38)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 3); (38%nat, 2 ^ 64)]
      [len; buf; ds_wrap X; cs_adler (ds_strm X)].
  Local Ltac rbb_fin Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [unfold RBREGS; repeat split; reg1 HR Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_wrap X) 1) as [T|T]; [|destruct (Z.eqb_spec (ds_wrap X) 2) as [T2|T2]].
  - rbb_run_open [false; false; false; false] buf len X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. rbb_fin Hms HR Hfr.
  - rbb_run_open [false; false; true] buf len X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. rbb_fin Hms HR Hfr.
  - rbb_run_open [false; false; false; true] buf len X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. rbb_fin Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x94 (adler32 returned): strm->adler := a0; on to +0xac *)
(* ------------------------------------------------------------------ *)

Lemma rb_c : forall regs m1 m X buf len A,
  DI m1 m X -> RBREGS regs buf len -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x94)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_read_buf + 0xac)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6u_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ RBREGS R buf len /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len A HDI (P8 & P9 & P19 & P2) P10 HA. open_di HDI.
  run_gen_open [(8, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (10, EVar 35%nat)] 6%nat NoDirs NoReads
    [(35%nat, 2 ^ 64)] [A]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|].
  split.
  { apply (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 m X _ 96 8%nat A HDI
             (zsl_upd_adler s6u_segs m strm zp S (ds_strm X) A Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      first [reflexivity | cbn; lia]. }
  split; [unfold RBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* E14c: +0xa8 (crc32 returned): strm->adler := a0; on to +0xac *)
Lemma rb_c2 : forall regs m1 m X buf len A,
  DI m1 m X -> RBREGS regs buf len -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xa8)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_read_buf + 0xac)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6u_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ RBREGS R buf len /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len A HDI (P8 & P9 & P19 & P2) P10 HA. open_di HDI.
  run_gen_open [(8, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (10, EVar 35%nat)] 4%nat NoDirs NoReads
    [(35%nat, 2 ^ 64)] [A]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|].
  split.
  { apply (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 m X _ 96 8%nat A HDI
             (zsl_upd_adler s6u_segs m strm zp S (ds_strm X) A Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      first [reflexivity | cbn; lia]. }
  split; [unfold RBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0xac: next_in += len, total_in += len (UBSan's pointer checks on next_in); on to +0xd0 *)
(* ------------------------------------------------------------------ *)

Lemma ss_ss : forall X a b, set_strm (set_strm X a) b = set_strm X b.
Proof. intros [] a b. reflexivity. Qed.

Definition rb_io (st : cstrm) (len : Z) : cstrm :=
  cset_total_in (cset_next_in st (cs_next_in st + len)) (wrap64 (cs_total_in st + len)).

Lemma rb_d : forall regs m1 m X buf len,
  DI m1 m X -> RBREGS regs buf len -> getr regs 18 = zw len -> 0 < len < 2 ^ 31 -> 0 <= buf < 2 ^ 63 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + len <= arr_len (cs_input (ds_strm X)) ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  let M := wbytes (wbytes m (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm X) + len))))
                  (zw (strm + 16)) (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm X) + len))) in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xac)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_read_buf + 0xd0)) : word) M s6u_rom)
    /\ DI m1 M (set_strm X (rb_io (ds_strm X) len))
    /\ RBREGS R buf len /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len HDI (P8 & P9 & P19 & P2) P18 Hlen Hbuf Hni Hnl Hti M. subst M. open_di HDI.
  zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n. zs_cell Zs (@zsl_total_in) C16.
  rewrite Ein in Hnl.
  run_gen_open [(8, EVar 34%nat); (9, EVar 35%nat); (19, EVar 36%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (18, EVar 35%nat)]
    20%nat [false; false; false] [RVal (EVar 37); RVal (EVar 38)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63); (38%nat, 2 ^ 64)]
    [len; buf; INP + cs_next_in (ds_strm X); cs_total_in (ds_strm X)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  replace (zw strm) with (zw (strm + 0)) in Hms by (f_equal; lia).
  replace (INP + cs_next_in (ds_strm X) + len) with (INP + (cs_next_in (ds_strm X) + len)) in Hms by lia.
  rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm X) + len) (wrap64 (cs_total_in (ds_strm X) + len))) in Hms
    by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
  pose proof (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 m X (cset_next_in (ds_strm X) (cs_next_in (ds_strm X) + len))
                0 8%nat (INP + (cs_next_in (ds_strm X) + len)) HDI
                (zsl_upd_next_in s6u_segs m strm zp S (ds_strm X) (cs_next_in (ds_strm X) + len) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1.
  pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _).
  pose proof (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 _ _ (rb_io (ds_strm X) len)
                16 8%nat (wrap64 (cs_total_in (ds_strm X) + len)) HDI1
                (zsl_upd_total_in s6u_segs _ strm zp S _ (wrap64 (cs_total_in (ds_strm X) + len)) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2.
  ex1. split; [exact Hms|]. split; [eapply DI_eqst; [exact HDI2 | rewrite ss_ss; reflexivity]|].
  split; [unfold RBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0xd0: a0 = len, the saved registers back, sp += 48, ret *)
(* ------------------------------------------------------------------ *)

Lemma rb_e : forall regs (regs0 : bvmap 5 word) m1 m X buf len (r : word),
  DI m1 m X -> RBS m regs0 -> RBREGS regs buf len -> getr regs0 1 = r -> ret_ok r -> 0 <= len < 2 ^ 31 -> 0 <= buf < 2 ^ 63 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xd0)) : word) m s6u_rom) (mkst R r m s6u_rom)
    /\ getr R 10 = zw len /\ getr R 2 = zw SP /\ getr R 1 = r
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ (forall r' : reg, reg_in r' [1; 2; 8; 9; 10; 18; 19]%bv = false -> getr R r' = getr regs r').
Proof.
  intros regs regs0 m1 m X buf len r HDI (C1 & C8 & C9 & C18 & C19) (P8 & P9 & P19 & P2) P1 Hret Hlen Hbuf. open_di HDI.
  rewrite P1 in C1.
  pose proof (u64_range r) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  run_gen_open [(8, EVar 34%nat); (9, EVar 35%nat); (19, EVar 41%nat); (2, EAdd (EVar 33%nat) (ELit (-48)))] 20%nat NoDirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63)]
    [len; bv_unsigned r; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); buf]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* a callee that only touches a piece of the callee area keeps DI     *)
(* ------------------------------------------------------------------ *)

Local Abbreviation RZ_agree := (DeflKit6u.RZ_agree ROM mem S p zp ds flush ra sp K FR HH).
Local Abbreviation in_GDo := (DeflKit6u.in_GDo S p zp ds sp K FR).
Local Abbreviation in_Fd := (DeflKit6u.in_Fd S p zp ds sp K).

Lemma DI_agree_frame : forall m1 m m' X (a n : Z),
  DI m1 m X -> agree_out [(a, n)] m m' -> sp - K <= a -> a + n <= sp - FR -> 0 <= n ->
  (forall x, m x <> None -> m' x <> None) -> DI m1 m' X.
Proof.
  ltac2:(KReplay.run1z (kr_t_ReadBuf6u ()) [] "#+{hp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q!s%$g002]g004CS1=Q1=g004aS1>p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf5f4f2O<g0060S1?g007=S1@g007]Q!s}$O2S1Ag008=S1B!s9%f2f1O4g008]S1CQ1AO1S1DO3f5f4O3g009=S1Eg009YS1F!t@+O2S1Gf3O2Q!sC$:6S1Hf4!s7%!sL'2FRO2!sH+SS1If4O2Q!v5$;1S1Jg00;JS1KQ1;f:f0O1g00;dS1LQ!vD%MO3O1Q1JQ!sI'1O1Q!s<%!v^%i201xpB1120f5Q!vMR;f:f8!vM$<FS1Ng00<aS1Og00=hS1Pg00?:S1Q!xh2?XS1RQ!y&4Q!s;,R!s+'!y7&SO1S1TO1S1UO1!s$,S1VO1S1W!s:/O1S1XQ!tB1!sq$RQ!sO5Y!sO7!s+%V!sR1O1S1Zg00@=!v3>O6S1[!vY1g00ALS1\g00AiS1]!sW$O1!tF$!{]$^O2S1_f;f9O;Q!va$CNS1`!wMP<f;g00D]S1af9!xq$F=S1b!s2&G[S1c!s2&I9S1df9O1O?Q1N!y'$=g00JWS1ef9O1Q1e!tp&O3!sG/L7S1f!sG%f!sG-K!{g$]!s?%!uR'O3O2!zs%!ycQ=f;f:O<f0Q1OQ1PQ1XQ1YQ1ZQ!vr3Q1_f=f;!vN$Q!vIR?f>Q1af<O1Q1b!s,%c!s,%df<!v50Q1e!s?%!v06Q1f!sB%!v'7<!v'9!tyT@f?Q1af=!ty%!s,$c!s,%df=!ty4=!ty>=!ty;=!ty5!w|SAf?f>!w|%!uUQBfAQ1af?!uU%!s,$c!s,%df?!uU4@!uU>@!uU;@!uU5g00MZ!ytDCfAf5O<!}F%NeS1g!sY/fC!sR'fAO8!sK%P6S1hQ1P!sB%fAO4!s>%QFS1ifAO1!s5%RcS1j!sM'p!sM&Q1?!tT+fC!uS$g00T2S1k!su%g00U<S1l!un&kfCg00VJS1mp,1pO1Q1_O3Q19!#86'!sr&0O!#8:&S1n!#8S+E!#8S3!#8N$!zh%!s$'!t9$!un1D!un+B!un$Q!ui%!s=$fB!uB&ifB!ud$Q!u_%D!sV&!u_4D!uD+!sf$Q!uU-DQ!uP5!u6-F!u6F!{,SFfDfC!{,%!uj1F!uj+D!uj/G!uj$E!uj+E!uj/G!sV$E!uj5G!uY+G!uj3G!ujAI!ujH!tl'H!tl$F!tl+F!tl/H!tl$F!tl5H!t[+H!tl3H!tlAJ!tlD!wVSJfHfG!wV%!uH$J!uH$H!uH+I!uH/K!uH$I!uH5K!u7+K!uH3K!uHAM!uHF!tW$J!tW/L!tW$J!tW5L!tF+L!tW3L!tWAN!tWB!vwSNfLfK!vw%ifL!u3/O!u3$M!u35O!tz+O!u33O!u3AQ!u3D!tK'P!tK$N!tK5P!t:+P!tK3P!tKAR!tK@!vVSRfPfO!vV%!u#$R!u#$P!u#5S!tn+S!u#3S!u#AU!u#B!t61T!s}+T!t63T!t6AV!t6>!v5SVfTfS!v5%!tj-V!tY+W!tj3W!tjAY!tj@!sh$X!sy3X!syAZ!sy<!ucSZfXfW!uc%kfZ!tU3[!tUA]!tU>!sf$\!sfA^!sf:!u;S^f\f[!u;'^!tBAa!tB:fR!#HrF`f^!#Hr%!#<A0a!sK'f_!#<A-!s=$f_!#81'_O!#Ak%W]S1o!sH$!t|-QQ13O1g00XfS1pg00YES1q!u>$g00YdS1r!#L%$[<S1sf_O1O2O7!t%$!#LB%\aS1tQ1=Q!sE'!uy&!|u1a!xN+a!x_3a!v[Ac!#BEI!x,Qcfaf`!#@76c!vt+a!vt/d!vt$b!vt+b!vt$Q!vo%d!vo4Q1pQ!ve&Q!v`$Q1sfb!v[2Q!vV+b!vV<d!vE+d!vV3d!vVAf!#EuL!uX$e!uX$c!uX+c!uX/e!uXIc!uX<c!uX<e!uG+e!uX3e!uXAg!#F?ugfefd!#Ag,g!v4$e!v4+f!v4/h!v4If!v4<f!v4<h!u{+h!v43h!v4Aj!#FaJifg!uC/i!uCIg!uC<g!uC<i!u2+i!uC3i!uCAk!#G8skfifh!#C?&i!uw/l!uwIj!uw<j!uw<!uf,l!uw3l!uwAn!#GgH!u7$m!u7Ik!u7<k!u7<m!t~+m!u73m!u7Ao!#HGqofmfl!x-%!uk$o!ukIm!uk<n!uk<p!uZ+p!uk3p!ukAr!#I#F!tU1o!tU<q!tD+q!tU3q!tUAs!#I1osfqfp!w@%!u11q!u1<t!tx+t!u13t!u1Av!u1@fc!#^eRvfuQ1afsO1Q1b!s,%c!s,%dfs!#^e'!yh$vg00^9S1u!ym;!un%aft!un%r!s5/!yy&!so+_GS1v!so-2!#kS'w!sw$!sz%O1S1x!t#'b!t#1b!t#9`SS1y!t#'wQ!se,c!se1c!se-g00a_S1z!sj'c0S1{!sj%!vW&1SQ1d!sX$6!sV%d<S1|!sV$!sH$!sD'4!sD%eKS1}!sA23!sA%feS1~!wiPwfv!sj'<g00h8S20!sN$!v{&!v%&!uI&!sQ'5O!#:v/!{9Qxfvfu!#3S,xQ!xdEv!xd1v!wc3yQ!x_,!w^/bfw!xE1w!s`6!x@:!s`0c!s`0z!s`&!x67w!x6&Q!x1%y!wn+w!x1&Q1}!s<2!}U%!x#Qzfy!se'<Q!wz-w!wz%!s,$!u'$!sL'!wz2!uv'z!vX<x!vX1x!vX3z!vX<!s`0c!s`0z!s`&!vX7x!vX1z!vB+x!vX-!s<1!vXW{fz!se'!vX0x!vX%!s,$!u'$!sL'5!{R]|fzfy!{R-|!w4<z!w41z!w43}!w4<{!w41{!w43}!w49{!w41}!vv+{!w4-!s<1!w4W~f}!se'!w40{!w4%!s,$!u'$!sL'5!zd7~!ut<|!ut1|!ut3~!ut9|!ut1~!u^+|!ut-!s<1!utVp+01@f~!sh'!uw0|!uw%!s,$!u-$!sL'5!z'Zp+01Af~f}!z-,!s9$!vY<~!vY1~!vY2p+01B!v\8!uM$!v_0!sR$!vL'!sE'!ve&!sB8!vkZC!tc&!sn+!vq/!s:&Q1b!s0+c!s0+!sX+5!yt0!u_'C!u_<A!u_4C!uC/A!u_1!sB4!u_ZD!tc&!sn+!u_3A!u_+A!u_+A!u_+A!u_,!y\VEp!w1+!yb%!vD'E!vD<C!vD4F!v$/D!vD1!sB4!vDZG!ss$!sn-!vD3D!vD+D!vD+D!vD+D!vD/!u1-G!tm/E!u11!sB4!u1ZH!ss$!sn-!u13E!u1+E!u1+E!u1+E!u1'!xMVIp!vY+!xM%!un'I!uR/G!un1J!sB/H!un]K!ss$!sn-!un3H!un+H!un+H!un+H!un,!th'K!th/I!th]L!ss$!sn-!th3I!th+I!th+I!th+I!th%!wVVMp!v6+!wV%!uM$M!uM/K!uM]Op+01N!sn&L!uM6L!uM+L!uM+L!uM+L!uM'!tJW!yl$O!sp&M!tJ6M!tJ+M!tJ+M!tJ+MO1O5!voVQ!un,!vo%!u/T!sm%!tU&O!u/$1Ng00iHS21!sG$O1Q1N!s}&!s6+Q1?g00j]S22!t4C!t&&PO1O8p+01S!sl%!#TX%!s3$Q1Gp,1K!#TV3p+01T!#Vd@!w+1Q!w++Q!w++Q!w++Q!w+ZU!u,-<!tR%f0Q!v=%T!v=2U!v='Q!v8LS!v8'V!sg%!v8-U!v8?W!#YvA!td-V!tdUT!td'W!sg%!td-V!td?X!td>!wt2U!wt+U!wt+U!wt+U!wtZY!u'-!wt+!v%,X!v%UW!v%'Z!t-$!v%/Y!v%?[!v%?!tRRX!tR'[!tW$!tR/Z!tR?\!tR<!wS2Y!wS+Y!wS+Y!wS+Y!wSZ]!u%-!|I,!uoOZ!uo'!sq$\!uo/]!uo?_!uo=!sg+^!sg?`!sg:!vV2]!vV+]!vV+]!vV+]!vVZ!t%$_!tr$!vV/!u+$`!u+?c!u+I`!u++`!u++`!u++`O1O5f!sZ3a!sZ+a!sZ+a!sZ+a!u`%!#hH1!s_$!#yv%\Q1w!$Ce,2S23!x<&!sX/b!sX-!$D97!#O;%!sM-f!sM2g00kmS24g00mAS25!tp&bO1O1Q!s5%!sW&1S26!t'0Hg00n`S27g00o@S28!$#l$o`S29!sm/O2O1S2:g011AS2;!sA/S2<O2Q1HQ27Q!sf$Q!sa%!tA'O2S2=O1S2>Q!s_%!tZ,?O2S2@!t_&EQ1IQ!sr%EQ2>Q2:!#O6&!#G4Yfp+0!tv%c!#k-4!wo$d!vn$!w]=e!w]Ie!w]9Q24Q!wS+e!wS%!wD2!vR3!sO'!w5%AQ!w0+!s<$S2BO2Q!vO2B!vO,A!vO1!uH7f!uHIf!uHFf!uHKf!uH,C!uH,!s<$S2D!uH5D!uH,C!xo`jp+01hp+01g!xo5!v,$h!v,Ii!v,Fi!v,Ki!v,,E!v,,!s<$S2F!v,5F!v,,E!xM>!tw$j!twFj!twKj!tw,G!tw,!s<$S2H!tw5H!tw,G!w|^np+01lp+01k!w|5!u\$l!u\Fm!u\Km!u\,I!u\,!s<$S2J!u\5J!u\,I!wS2!tN/n!tNKn!tN,K!tN,!s<$S2L!tN5L!tN,K!w&[22p+020p+01o!w&'!u3-20!u3J21!u3,M!u3+!s<%S2N!u35N!u3,M!{-4!t/72!t/,O!t/,!s<$S2P!t/5P!t/,O!v:Z6p+024p+023!z>/!tl74!tl'!ti,!s9&!tf3!sE'5!sE&!tr&!sx4!sF&!s&$2!sf66!sfB6!sf,!uqV:p+028p+027!uq%!tK18!tKB9!tK,g012d!tMC5flushp,2ra!tZ2,2HHO<!uv$NQ1E!s?&sp!tK$!s0$g014=S2QQ1wQ1Q!$j&&!s%+!#~T$2RO!zJ&SO1S2TO2S2UO2O2S2V!t'+Q1Ip,1SO2S2W!s5$!$U~%!$jb:2!t5-!$#f'2XO1S2YO1S2Z!tB%!s$/S2[O2Q2UO2S2\O2S2]!tL%g014ZS2^Q1I!#{q'!v~%1H!#|&+23O2S2_Q!u1'`!u1/!#s}'!s^,v!s^0a!s^+b!s^1y!s^3!#mc'!#F7$!#6]'2S2cO2S2d!sp+e!sp1m!sp'S2f!ss'!s:&Q1_O2S2g!us&hO2S2i!sd1{!tV3!s7&!wH32RO1S2jO1S2k!vu'lO2S2m!tf+n!t$/g0156S2o!z0$!t--!s8+Q2@O2S2p!se+q!sb/6BS2r!sb,2^!sb$!s8'!#:-%26O2S2sO2S2t!sm+uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|!~;%2VQ2|!}^V?p+02=p+02<!}^$!sn&NQ2]Q2{!swVCp+02Ap+02@!sw%!sn%NQ2`Q2z!swVGp+02Ep+02D!sw%!sn%NQ2bQ2y!swVKp+02Ip+02H!sw%!sn%NQ2eQ2x!swVOp+02Mp+02L!sw%!sn%NQ2iQ2w!swVSp+02Qp+02P!sw%!sn%NQ2nQ2v!swVWp+02Up+02T!sw%!sn%NQ2qQ2u!swV[p+02Yp+02X!sw%qQ2ug017M!#7Pg!#6H$2FR!#7L&FRp,1KO2O2g018_!sr&3HWF!#:z+!$26&!$o7'!|y%!$yI'!#80+6O1S2}O2S2~O2S30!s|$:4S31!u4aQ1q!$3]&g01;IS32g01<4S33!sA-!tf&I!u$'O2S34g01<LS35g01=1S36Q1=Q33Q27Q2^g01=PS37!sj$Ig01>2S38Q1=Q1IO2S39!$4z+!uz&!sD&!t-,:O<g01>LS3;!#<Y2]!#<Y$S3<O1S3=!#6J%27Q3<!s>%>Q3;Q2=O1S3?!sD'>O2S3@g01?1S3AQ1wQ2TO2S3B!uQ'wO2S3C!sU'T!uj+2UO2!#YS'000S3D!#7d&!sY$Eg01?YS3Fg01@5S3G!t&%f1O3pB0000i212HapB0121S3HQ3EQ3F!t6'!t'/!sF$IQ!tl&}O2S3JQ!ta,}!ta,~!ta3K!s|&!tL&}!tL,!tF'L!tF1~!tF3MQ1Cg01@YS3N!x{$AES3OQ!s3'eS3PQ1=!s3$BCS3Q!s3+aS3Rg01CES3S!s;'D0S3Tg01DOS3UQ3Ug01DoS3Vg01EOS3WQ1=g01F:S3X!y',Yg01F]S3ZQ!s<&!x{,[O4g01GDS3\O7g01GdQ!t;&Q3VO2S3]g01HFf0f2Q38g01I8S3^g01IXS3_O2Q1KQ!s6$J8f0f2O2Q3_O3dg01Jd!tO%f1O3O4S3`i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q34f0i257__arith!s<$5i268__sat177!s8$6i27!s8'8!s8$7i28!s8'9!s8$8i29!s8&80!s8$9i2:5cstr!s5%:i2;4cstr!s4$;O4Q32Q33!|Z,p!s%7xO1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3g!yp&!#4>&!#E%$4O1S3hO1S3iO2S3jQ35Q!~E1Q37!~#5:Q3gQ3i!~0&!sb%kO<Q3=Q3>Q3?Q3@Q3BQ3DQ3HQ3IQ3JQ3KQ3LQ!zA$!z/$Q!z7&Q!z2&Q!z,&Q3R!xf,TQ!yq$Q3VQ!yg$Q3[Q!yR+!tE%lO4Q3\O7Q3]Q3`!x@%!x4%!x''jf!vy%5!wl%!w`%!wT%!wH%!w?%!w7'O@g01KCS3mg01LPS3nQ1AQ1qg01Ll!#6X$1S!#6e&!#7,,O6S3oQ!%8l&Q1IQ1IO4S3pO4S3qQ!sm&!vh&3oQ3pO4O2Q!#8+f3c!y<'qQ3c!#7p-2XO1S3rO2S3s!xJ:qQ1IQ39!sk$r!x@'!sX$tO<Q!#7@4^!#7@&uO1S3v!#7@,u!s>%w!xo~Q3Y!xo-!tt$x!xoDs!xoQ!vj&3cQ!|C'3r!z'&y!vb9!vY&t!{|'!{q$vQ!v$~1=Q3x!v$$!{fEy!{fSQ3mQ!zp+3c!zk,g01NES3z!$m]Ep+02`p+02_O;S3{Q1!%5_Rp+02b!sl$!#iB$2_!#nl&!s0%c!s0+d!s0&O?S3|!t7$!#Ww$e!sH+!%3H8!sE+!%3K5!sB+!%3N0S3}O2Q3z!$l41!uc%!uG'!sa$!$l:+!sC,!s?$4S3~!sB$i!t2+N!$@A'2`!$\MG!ug'2S40O7S41!uM-t!sI4!$Xz$S4!us%!$X}+!t>$O3S4!$5B$k!tw+Q1lO3S45!s=-!$Y40S46!#tX42b!#tX9S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=!yo%`Q1@Q1A!#6@'p+02^p+02]O4Q1DO3S4>p+02a!w45p+02Jp+02[!sa$!#YH%Sf0!}u$f0!#XA%g01P:S4?O2S4@!#I+%QKS4A!tH6!zz&!tH%f!vf$B!#5c5!#sB%S4CO1!#5`+4CO1O2!~[Ap-0!t<%!s%4@Q3Ng01RYS4Dg01SES4E!#B'$SnS4FQ1=Q3eO2S4GQ!s?$Q!s:&bO2S4H!s:1aO2S4I!s4&!#I`'S4JO3O3O3g01TWS4KO2!tE%Q4D!sf1dO2S4L!s:1cO2S4M!s:'I!sC01xO2S4N!s4'qO2S4OO3S4PO3S4QO3O3Q!t=%!#5Q$O3O3S4RQ!#E\+UCS4S!sw$!s+-!#5o%f4!s6%g01UaS4TQ1=f6O2S4Uf7!sJ'O4O4f2!s4,f1!sp85!s627Q!su%!zi$VO4S4WO4f3!s|/Q!#G7+V?S4X!#7B6g01VcS4Y!sB:WGS4Z!#7z8!#89=g01WkS4!{C%4O2S4\g01XNS4]Q!s<&RQ2j!xH%^!#8^'!#93>4^Q3Zg01Y5S4_!s7$\!sq&2XO2S4!~v$a!sq&O7g01Y!uf8O5S4bO7S4cQ1LQ3UO1Q!v79Q!unV!uS'!#^\$XO1S4d!u[%eQ4]Q!uaOQ!u\&e!#>y%2[O2S4fO3S4g!u\+!u9DY!u9V_!x/%Z<S4h!uJ-!#fA%2S4i!u]-!s9&jO3S4kQ!s-%l!ub$e!ubIg!sS$k!uIL!stAa!st$!u,%!tu+3O2S4mO3!t2&S4n!t3ak!t3$\!su+o!su`!#DN$4m!su+p!su'g01Z_S4q!sc7f9O6O8O8O8S4r!s/%!#B-:i2<4__x1pB012<i2=4__x2!s4$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x7!s4$Bi2C4__p!t0%C!#8v:g01[CS4s!#;5$f3f6!#;3$6Q1Hf3f4O2S4t!#;'%[]S4uO2S4v!sT&6!#5>$wQ2^f7Q1Hf6!{x&xO2O2Q4s!#hy&F!%]1$S4y!s,%z!s_%{!sF%f7!s]$Q4y!#r+$!s:$!t&&|Q1Ff5f!#Am$4}!sC$Ff6f5O2!sG%~!#Kl$f5O2S50f=!#X;-!#XA%51!s;5pB112<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Cf0Q4uf9!#B_&gp+02h!#EA0f7f8f;p+02cp+02dp,4HFR0O>!#G]Li2D3Hin!wy$DQ1JQ4BO1ei2E2Hx!s;$E!s+$0g01\:S52Q4>p,1SQ4?O3e!#?>5_!#?>%53O1S54!#?A+5!#3%$55!#?DH!#K#1!#;&$!sg$6!#K+'!#7Wm3Y!~'$!}4+57Q!}#:3O6S58!#4O,57!}&=!|z%!{v%S59!uS'!#ei%f0O2f!#oe&If1!#^4/!y@%CS5:f0Q2\p,1SfTO3!xHMS5;Q54Q!w79A!#f:&7O1S5<O2S5=!#`\+5<!#`\+QQ1w!s7$S5>!#`g15?!#`g/5<!#`g35@!#`g/!sh0!sF$A!xjF!x`\58!#;%EQ4mQ4fO3S5BQ4]g01]JS5C!y&$!#`w$wO2S5DQ11Q2SO1O3S5E!#:D4!t6@!t$$Q!s{%5DQ18O3S5F!sk'!ySH!yP+f!#H|$Hf0Q!#zY'!#4p'1!#5c$5G!w03<!#3Y'2W!y`$V!y`Ci2F!#`}&1!s8$Fi2G!s8'!tu%G!z+1HQ1EQ4@!tI$eO;Q3zQ3~Q4=g01]mQ!#Lq3!#Lm&F!#Lm'!#L=7!sJ$^!#M_&5!|B$S5J!#4$5a!#4$&KO1S5L!#4$,K!s>%M!#W{B!#LC;!#J|,!#Jq'!#Jf'!#L#'NQ!#Kd&!#JJ'!sc2G!sc4IQ4O!sX0!#J|+!#5R+S!sQ$!s+%TQ1=f4O2S5Nf2Q4UO4S5O!#JI+!sE$5O2S5Pf3Q4V!#Iu-!#DLQ!#Fv]SO2S5QQ4]Q4j!#D,Hj!#Fi+5Q!#IG&RO2S5RO3S5S!}$,4b!#Fn}!#Db&`Q4\O3S5T!s-$!#8i/!~IHT!#FFh5S!#FF,`Q4i!#F;'!s}aT!ts$Q!srg!#F5%i!sr2g01_O!ymm!#7O&!#q2+!$1q'!%v`'S5UO2!ws&!z4U!t'0!%x#-!s%/2Q2YO1S5!%vk3O1S5WO2!we+O7!#He&!#H`>!#8/,=!#HH$!#H@$!#H8$!#H0$!#H$$Q!#4J7!#Gj'5f!#{L$f1Q1Hf5f6O2S5X!#G8$u!#G=15!#3D$Yf4!#?c+5GQ5Y!#9>,7f8O2S5Z!#Fw$4!s@+Ff7f6O2f8!#>]&!t8%[!#@`&Hf5Q5UO2!#II/5Q!v9$!t[%!#G=7!#GO[f0p+02f!#GE$!#G@08p,1Sf7f:p!#ee&c!#GD&<!#;@@!#:t-!#G$-Q5;Q5HO:Q3~eQ3z!#d6,4<p+02BQ3zQ41Q4;g01`3!wg$2!wp$!#dR&b!#dR;f0!#dQ/`!#:O$\O7i2H1z!tN$Hp+02>!#ho$1]O6!s},a!#eQ?40O7g01`OQ1PQ5I!v,+!s\A5\p+02\!ta$!xJ%!sS&!#by-!sh-\!sk,_O2S5]!x`'!#=j6!#>D$!#c%-5^!#=g5c!#=g&_O1S5`!#=g,!#gF$5a!#c/Z=Q!#`H+Q!#`C4!#_G08Q4VO4S5bf4!#`',!#`7T8!#=4%!|i$cO4S5dO4S5ef3!se'Uf8!#`E-!#=PE!#]S~!#5X$SO1S5f!w6%g!#]SY5gg01abS5h!v-$[Q5!#\?,2YO2S5i!#6|&^O2S5jO3S5kO3!#6N,!#>1wlQ4]Q5g!uGI!uA&Q5k!#9[%!#]CL!#\XD!#\'D!#[V+!#QP::!#[Q'5l!#9oji2I4__x8!s4$I!s+$C!|f@!#Zu+7!#3/$7Q!#Zl$Q4uO2S5m!sF&!#9Y%nQ2^f8!#Z0$!#3K-\f6!xz&oO!$T9&!#:d$4z!s`%p!#9h%8Q1\f7!sS&q!#Zr+4}Q4~Q50f>!#9X4S5r!#9m^!s+$I!#Mi'4uf9!#5a,!#vw&p+02hp+02i!#ZS:dp+02e!#:5&?!#:5QDQ1JQ5^O1S5se!#:G02Q5!$I3+Q5]!#ZI8`!#6^&tO1S5u!#6^,t!s>%v!$/7~3[Q4]Q3[!}3+!#~D91E!$1q/3O1O2!#~VNQ1EQ2!$2$'!sl/eQ5uQ!u[D59Q!#Yy$!%aE+fE!#Y~N!t4<5=Q5?Q5@Q!#XT8!#^C5!#8u$TQ1=f2O2f!w8+!#8xE!#8V8!#3P94O6!#H_I!#7p%jQ!#7Z$w!#5q$!#XpS!sv23[Q5w!#Rs$]Q!#XxP=!#4R3Nf!#FU&0Q1\f1Q1^O2!#Y04!#4+02!sL&O2!#YA8=!~\+2f!$FR,!y8+GO4!y8FF!s+$!#Y>/f0O?i2J5Hpend!s9$JQ3zQ43Q4:p+01]!s4$4Q49g01bE!$%J/!#YT%+02:g01cXQ4>Q1[!s@1[Q1=Q5Jg01dl!$-H=f1Q5LQ!#Y%Bp-0!s%/Q!#8d:1=!#}<8!$=[$3gO1S5x!#3z$y!#Xq,N!#Xf'S5z!#}~9gO2S5{!s:%g01f>!s-&g!t-$^O2Q4GO3S5|!#ZM,Q!#Yh,S5}!t$3!tR,!t1%fO2!tc-J!sc0~!sc&!s/+!tn25xO2S60!#\+3H!uT&!so'61!sf&!s/b!vF+!uM+!s/,z!s/N!t^l!v?4!t:0!#^++O3O3S62!s1'!s$S!#IDC4Vf9!#6,+S63!#ID1!#_K49O2S64f5!sM-9!$'2/!t;75c!t515!s5/!#I`-!sL06!#`5~!#`5<R!&V`$2S67Q4]!#Zc,!scAi!#IP+67!#JL+3h!sr%8O3S69O!#`?~!#`?4m!$#Z$6:!s-&;Q!$,9'4dO2S6<!#I[M6<Q5kO3S6=Q4]Q6:!#KK~Q!ty&\!tnN4\!#np$6>!tnS!#upV[Q4]Q5!y2+!#>q9;O6S6?!#b'a69!#cv,m!yq'6O2S6@!#d%h6:!vQ$7!srg!#d%$6@!srg!z7&@!#ch32Q!#bL+S6AO2S6B!#ck2!tG+!#3$l!vF%!~p+S6C!~sHm!~U-!#4]m\!#4MS6>!tXE!{/9<O6S6D!s[R=O6S6E!s[R>O6S6F!w|p<!vGU=!vG-!tv9?O6S6GO7!s$-8!s$1!#Vfd!#V^$i2K4__x9!s4$K!#I@$i2L4__p!$3o$Li2M4__p!$3o$Mi2N4__p!t6%Ni2O4__p!$3o$O!#ErM!#W['7f2!#W[$2Q5Z!#W[+6H!#j`/1f2O2S6I!s,%Jf5!#Jd'5Q5oO2Q6IO!$3S22f3O2S6K!s,%L!sZ02[O2Q6K!#KT$!$jZ-f8O2f<!sP+;f<O2S6M!$4K$:!#L+'F!#l`$!sD%N!#k_%!s],=Q6A!#kz%!u_'Q1Ff8f9O2f:O2S6OQ2^f:f8!u++!v'$;f:!v'%:!tK$!tu$!sH&fBQ4sfCQ4sfD!sW,<!st%P!sZ+<Q1\f=!#M`'O2f!%4U,!$+z0!#m-p!#Z?,K!#Ng$!s+$L!s+$M!s+$N!s+$Of0!v3-!$z=%!#oE%f8Q2mO!xR$Q!sH&!$yW'f8O2S6R!sL&pO2!x'/y!sm4d!sm%S!sH'v!sH4a!sH%T!sH'u!sH4_!sH%UQ3!#o[0FR!#Q65p,1Sf8!#\a%spf7f9f:!#\c$!#or/p,5HK176OF!#QdE!$Xw&!#aC$!#\[%O6O6Q3zQ45Q48Q19!u7%!$Q'%gPS6VQ18f0O2S6W!#s<$6W!%&g'l!xw&+02Yf1p+028f1f0!y3%!#]g,45e!t2$6Q47!t2+!#]w+!t$-2g!sw24!sw96e!$Tv$!sP-3!sP7!#kN$!s$,Q3{!tY$3|Q3}g01h:!$cK`!wX+!#TP$!$[8J!$/u%Op!#U$/iOp!$\JA!$/Q+!#U7y!#TV4!#R['!#TT&Q!#T:+!#Rm-O!#O3,!#Rq$X!#P[&X!#PR2!t'54L!#V,/6Y!sb3!s/,Y!s/4!sJ=!#Rn+!t[5!#SUOY!s/c!#Ryw65f4Q4V!#t}?!sP&!#R[/!#Rs/3Q!#Qv~!#Qv76@!#QfZ@Q67O3S6Z!#A+,b!#O?~5!tsJ!#sd$i!#uq/5fO2S6[Q5jO3O3S6\!#QE~!#QE0`!u+N4`!#QE%]!#QE~!#QE/6!#mM'!#Q&dZ!#Q&0\O3S6^O!#O:e!#Pz%!#P-g!$5}%!$V''6_!#P}e4\Q!#P[j!#P-H!vv+!#P-q`!#Qc1`!t[H]!t[D!#On<!#OS<!#O8p5i!#O8T\!uN,!#Nu~!#Nu+!s+$!#Nm%!s+$L!s+$M!s+$N!s+$!#NMN!#N,'6Jf6!$YT+Q5q!#Mr26L!sG'4x!#MX89!#MX+!#MO&7!sM$!#M?'9!t0+:!#M?2!#M/%!#MD$;O!$#l+NQ!#LT/!#M0C=!#Ma/=Q1\f>!#M,~!#M,i!#Lf$!#LU&!%GG0!%OI3h!$#4$!s&$!v+%6SQ6TQ!#Kx1!#Ks9!$<c+!#Kxv:!#II-Q19Q4AQ5I!#JV$!wk'!#HN$!#Ku$1O2S6a!#Js%aQ1Hp!$uo+!xX&u!$xP/df2O!$xP&f0!sw,a!sw&2O2S6b!sw&b!sw&!$:e%!xq%tf3Q5`Q!$:2BQ!#HG:!#s~+MQ4P!$PO:!$Pz'!$tk'J!$POK!$P5,5P!$s#8!#>#Q!#7NH!#?K'5QO3S6c!#?EK!#=3@cQ4]Q!#>#n!#Aj+!srB!#=R-!#<<_;!v%+!#7xfQ!yq6NQ1Ef4!#^T+1Hf4f!&;E'EQ5X!#^O$!$IY'6Kf6O2Q!$II+F!sW%S6d!$IK-Q6d!sm'!#5,^!$I6$!$5{'FR!|}&:O2!#3P,p!$6%3:!#3BM!#Ue%f0O1Q4u!~W3ff4!~W-n010!s#%i2P1H!s`$Pf0O1n20!sA'2110!s3&!#4D/!%Ksgx!%:m+1xO2Q3C!%:ZA1xQ1w!%J~&wO2S6eO<!$fu<!%:'p5D!#@e'!%7%:C!%9xW1x!%9x'1w!%9x$6f!v$:!uw$6e!%9x-!uu~!uu%5DQ!%9xG6f!%9x_1x!%Ae,!~,'!#b:+!$NH'!#:t$Q5^!#9xF!$M+U5N!#V^-S6g!$L`A4Vf8Q5cO4!$%i$U!$L9~!$L9GRQ!%&^%6hQ4!$L1W6h!#U0%5DQ5RO3S6iO3S6j!#:kK!#TzV!$Kf$6h!t|H6j!uQ$!$K[5!$J+l!s+$!$I|E!$I\$!$IS3wf6!#E3'4sQ!$I9/Q1w!#IP%!$I6%!$HqlS6k!$Ht'!&hD'e!$HtF:p!$Hte!$Hl9!%lr,3ei2Q3A0!w\%Q!%M0ha!%M0,!#G1%!%]z%!%pS'6lO2S6m!%M5BaQ6l!#9Y%!sX%n!#9Y~!#9Y0!$&,$!tE%o!#6mCm!%L^Xa!#9d'6l!#9d%p!%L^9!v&$6n!#9d~!#9d36o!#9dIp!%L^`a!#9d7v!#9d3a!#9d~!#9d%!#9O08!#9O-!#K~,S6q!#if,!$_1$!#9d~!#9dG5VO2S6r!#9_ZrQ!#9Q$s!#9Q~!#9Q&r!#9QHs!#9Q~!#9Q4Q!#7W,v!#7W~!#7WOv!#7W0R3A0!u\%R!#7Whb!#7W,b!#7W+^O2S6t!#7JBbQ1^!#I}&!sX$u!#I}~!#I}1j!#4HCt!#7?Xb!#I}+^!#7?%v!#7?9!uw$6u!#I}~!#I}4j!#7?Iv!#7?`b!#7?7y!#7?3d!#7?z!#Ih34Uf5Q5d!#y4$q!#6p~!#6pF2ZO2S6w!#6pZw!#IQ+!sv%3hO2!#wX$x!#7'~!#7'&w!#7'Hx!#7'~!#7'@!&2^'f!#7'~!#7'F!tX'2cO3ei2S3A0!$_O$S!#7'hd!#7',d!#G\/SO1S6yO2S6z!#73BdQ6y!#GW&!sX${!#GW~!#GW7!tE$|!#4GCz!#7>Xd!#GW+y!#7>%}!#7>9!v&$6{!#GW~!#GW4|!#7>I}!#7>`d!#7>7{!#7>3m!#7>f!#7;E!s+$!#GZ&7Q4UO4f5Q!%`^<!#Z&~!#Z&=!%#5%6~!#7WZ~!%]b&lO2O3S70!#7L~!#7L&~!tvH70!#7L:!%YUB!#7LQ!#Yv<!%X:$!%X10l!#Yl+!%Wi-l!#Ye,!%Vpl!'+_+!#8tQ!%VuM!#8t@!&DV&2lO3ei2T3A0!sv%T!#8thf!#8t,f!#8t/5O1S71O2S72!#8tBfQ7!&8$&!sX%3!#8t~!#8t6!tE%4!#5}B72!#8tXf!#8t'71!#8t$75!#8t9!v&$73!#8t~!#8t374!#8tH75!#8t`f!#8t6!&JM'!#8u,t!#YN~!#8m24Q5b!$C~9!%9I-!sZ08!#9I$!%9[~!%9[RRQ1TO!{,$6!#9DY76!#Jd&k!#9D$7!#9D~!#9D%76!#9DH7!#lB~!#lBV1Ef6!$W;+4|!#9L05Z!#l+t!#9K&2s!|C,!#KE~!#KE>!&U;+2sO3ei2U3A0!sk%U!#9Phe!#9P,e!#9P-2RO1S78O2S79!#9PBeQ78!#9P&!sX$:!#9P~!#9P7!tE$;!#6YC9!#9PXe!#9P+8!#9P%<!#9P9!v&$7:!#9P~!#9P4;!#9PI<!#9P`e!#9P7o!#9P4p!#9Pi1!#k{F!#[h'9Q5c!%%kA!#9P&!%LZ29Q64!#~}&!s?$63!sn1!#9m~!#9mEUO2S7=!#9hZ!$x='8!#:e+!%%t$O3O3S7>!#9x~!#9x&=!#9xH>!#L>;!t`:!%Kqp6?O!$Kw~!#;:A1!%KW/!#;=+!%KW+!sC&8f9!sC%9!$$^$!#;_$O!%K:,!$K,+9Q5ZO!%K,4?!$;O=!#<1`K!#<71!$I;+?Q2>!#<:R@!#4`L!#<:@!&k3-3ei2V3A0!sq%Vp+02WOOp+02NO4O4i2W3A0!tB%Wi2X3A0!%s[$Xi2Y4Wlbs!s4$Yi2Z3HK!$J8$Zi2[3HI!$Q5$[i2\4HOUT!s4$\!$lX$!$=',12!s/&!sF$Pi2]5Hstrm!s5$]!sU+1!sU;^3HP!yr%^!sSE_3HHD!s3$_!sSE`3HPV!s3$`!sSEa2HW!s2$a!sREb2HS!s2$b!sREc3Hsp!s3$c!sS?2!sS$d3Hol!sS$di2e3Hao!s3$e!w;Ef4Eout!s4$f!sTEg3E!&,N%g!u8Eh2Lh!s2$h!sREi2L!uc%i!sREj2Lw!s2$j!v7Ek2H!$Xm$ki2l3HGR!s3$li2m2MF!s2$m!t?En3HAG!s3$n!sSEo3HR!z$%o!sSEp3HR!tn%p!sSC!wcEq2Z!xe%q!sREr2Zi!s2$r!sREs2Zs!s2$s!sREt2C!xb%t!usEu2C!xb%u!sREv2C!xb%v!xbEw3_H!%-'$wi2x4Epb!|%%x!t5Ey3_H!$KC$y!sSEz3_H!&;>$z!sSE{3_H!s3%{!sSE|2_!$L7$|!sR'1!ud<}4HGR!s`%}i2~2MP!s2$~!t4D302MSpB0130!sRE14Hag!|?$31!sTC!s+$J!szE25Hlen!yq$32!sUE33Har!sS$3!sSE43Hsc!sS$4!vaD353HS!yG$35i362HR!s2$6!{TD372HB!sR$7!t3+0!t3;83Hg!u5%8i392Hn!s2$9i3:3Ha!y]$3:i3;3Ha!t,$3;i3<3Hag!s3$<i3=3HDI!s3$=i3>1!se%>i3?1a!s1$?i3@1X!s1$@i3A2m'!s2$Ai3B1m!s1$Bi3C2m!t9%Co").
Qed.

(* ------------------------------------------------------------------ *)
(* adler32(strm->adler, buf, len) from read_buf (its frame is SP - 176 .. SP - 48) *)
(* ------------------------------------------------------------------ *)

Lemma rb_adl : forall regs m1 m X buf len adler (d : list byte),
  DI m1 m X -> RBREGS regs buf len ->
  rdn s6u_segs m (zw buf) (length d) = Some d -> Z.of_nat (length d) = len -> 0 < len < 2 ^ 31 ->
  1 <= buf -> buf + len <= 2 ^ 63 -> (buf + len <= SP - 176 \/ SP - 48 <= buf) -> adler_canon adler ->
  getr regs 1 = ((waddr! (AddrU.f_read_buf + 0x94)) : word) -> getr regs 10 = zw adler -> getr regs 11 = zw buf ->
  getr regs 12 = zw len ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_adler32) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_read_buf + 0x94)) : word) m' s6u_rom)
    /\ DI m1 m' X /\ RBREGS R buf len /\ getr R 10 = zw (adler32_upd adler (bZ d))
    /\ agree_out [(SP - 176, 128)] m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len adler d HDI (P8 & P9 & P19 & P2) Hrd Hld Hlen Hb1 Hb2 Hbap Hcan P1 P10 P11 P12.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & HROMm & _ & MF & _) & _) & _). unfold mapped in MF.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof Hcan as ((Ha0 & Ha1) & _ & _).
  destruct (ADLER m regs adler buf d (SP - 48) ((waddr! (AddrU.f_read_buf + 0x94)) : word) Hrd
              ltac:(lia) Hcan ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; intros x Hx; apply MF; lia)
              ltac:(unfold ADLER_FR6U; lia)
              HROMm ltac:(apply ret_ok_even; reflexivity)
              P1 P2 P10 P11 ltac:(rewrite Hld; exact P12))
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  unfold ADLER_FR6U in Hag. replace (SP - 48 - 128) with (SP - 176) in Hag by lia.
  exists R, m'. split; [exact Hms|].
  split; [exact (DI_agree_frame m1 m m' X (SP - 176) 128 HDI Hag ltac:(lia) ltac:(lia) ltac:(lia) Hgr)|].
  split.
  { unfold RBREGS. rewrite !Hfr by reflexivity. repeat split; assumption. }
  split.
  { change (reg_get R 10 = zw (adler32_upd adler (bZ d))). rewrite A10. unfold adler32_upd.
    rewrite (adler32_z_spec_canon adler buf d Hcan) by lia. reflexivity. }
  split; [exact Hag|]. split; [exact Hgr | exact Hfr].
Qed.

(* E14c: crc32(strm->adler, buf, len) from read_buf (crc32_z's frame is SP - 160 .. SP - 48; the contract from the DKH's
   rom_local6u,          ) *)
Lemma rb_crc : forall regs m1 m X buf len crc (d : list byte),
  DI m1 m X -> RBREGS regs buf len ->
  rdn s6u_segs m (zw buf) (length d) = Some d -> Z.of_nat (length d) = len -> 0 < len < 2 ^ 31 ->
  1 <= buf -> buf + len <= 2 ^ 63 -> (buf + len <= SP - 160 \/ SP - 48 <= buf) -> 0 <= crc < 2 ^ 64 ->
  getr regs 1 = ((waddr! (AddrU.f_read_buf + 0xa8)) : word) -> getr regs 10 = zw crc -> getr regs 11 = zw buf ->
  getr regs 12 = zw len ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_crc32) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_read_buf + 0xa8)) : word) m' s6u_rom)
    /\ DI m1 m' X /\ RBREGS R buf len /\ getr R 10 = zw (crc32_upd crc (bZ d))
    /\ agree_out [(SP - 160, 112)] m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len crc d HDI (P8 & P9 & P19 & P2) Hrd Hld Hlen Hb1 Hb2 Hbap Hc P1 P10 P11 P12.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & HROMm & _ & MF & _) & _) & _). unfold mapped in MF.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  destruct (Crc6u.crc32_run6u_rl ROM (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m regs crc buf d (SP - 48)
              ((waddr! (AddrU.f_read_buf + 0xa8)) : word) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; intros x Hx; apply MF; lia)
              ltac:(unfold Crc6u.CRC_FR6U; lia)
              HROMm ltac:(apply ret_ok_even; reflexivity)
              P1 P2 P10 P11 ltac:(rewrite Hld; exact P12))
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  unfold Crc6u.CRC_FR6U in Hag. replace (SP - 48 - 112) with (SP - 160) in Hag by lia.
  exists R, m'. split; [exact Hms|].
  split; [exact (DI_agree_frame m1 m m' X (SP - 160) 112 HDI Hag ltac:(lia) ltac:(lia) ltac:(lia) Hgr)|].
  split.
  { unfold RBREGS. rewrite !Hfr by reflexivity. repeat split; assumption. }
  split.
  { change (reg_get R 10 = zw (crc32_upd crc (bZ d))). rewrite A10. reflexivity. }
  split; [exact Hag|]. split; [exact Hgr | exact Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* from memcpy's return to read_buf's: the checksum, next_in / total_in, the epilogue *)
(* ------------------------------------------------------------------ *)

Lemma RBS_write_other : forall m regs0 (b : Z) bs,
  RBS m regs0 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (SP <= b \/ b + Z.of_nat (length bs) <= SP - 40) ->
  40 <= SP <= 2 ^ 63 -> RBS (wbytes m (zw b) bs) regs0.
Proof.
  intros m regs0 b bs (C1 & C8 & C9 & C18 & C19) Hb0 Hb1 Hd Hsp. unfold RBS.
  repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia | lia | cbn; lia]).
Qed.

Lemma RBS_agree : forall F m m' regs0,
  RBS m regs0 -> agree_out F m m' -> disj_franges F (SP - 40) 40 -> 40 <= SP <= 2 ^ 63 -> RBS m' regs0.
Proof.
  intros F m m' regs0 (C1 & C8 & C9 & C18 & C19) Hag Hd Hsp. unfold RBS.
  repeat split; (eapply (cell_agree_out s6u_segs F m m'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | assumption]).
Qed.

Definition RB_CLOB6u : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.

(* the z_stream after the checksum and the next_in / total_in moves *)
Definition rb_tcs (st : cstrm) (wrap len : Z) (bs : list byte) : cstrm :=
  rb_io (if wrap =? 1 then cset_adler st (adler32_upd (cs_adler st) (bZ bs))
         else if wrap =? 2 then cset_adler st (crc32_upd (cs_adler st) (bZ bs)) else st) len.

Lemma rb_tail : forall regs (regs0 : bvmap 5 word) m0 m X buf len (bs : list byte) (r : word),
  DI m0 m X -> RBS m regs0 -> RBREGS regs buf len -> getr regs 18 = zw len -> getr regs0 1 = r -> ret_ok r ->
  rdn s6u_segs m (zw buf) (length bs) = Some bs -> cells s6u_segs m buf 1 1 len (fun i => bnth bs (Z.to_nat i)) ->
  Z.of_nat (length bs) = len -> 0 < len < 2 ^ 31 ->
  1 <= buf -> buf + len <= 2 ^ 63 -> (buf + len <= SP - 176 \/ SP <= buf) -> (buf + len <= strm \/ strm + 112 <= buf) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + len <= arr_len (cs_input (ds_strm X)) ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R r M s6u_rom)
    /\ DI m0 M (set_strm X (rb_tcs (ds_strm X) (ds_wrap X) len bs))
    /\ getr R 10 = zw len /\ getr R 2 = zw SP /\ getr R 1 = r
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ cells s6u_segs M buf 1 1 len (fun i => bnth bs (Z.to_nat i))
    /\ (forall x, m x <> None -> M x <> None)
    /\ (forall r' : reg, reg_in r' RB_CLOB6u = false -> getr R r' = getr regs r').
Proof.
  intros regs regs0 m0 m X buf len bs r HDI HRS HRG P18 P1 Hret Hrd Hcl Hlb Hlen Hb1 Hb2 Hbf Hbs Hw Hcan Had Hni Hnl Hti.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _ & _ & _ & _ & _ & Hstrm & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  apartF 0%nat 6%nat A06.
  assert (Hbuf : 0 <= buf < 2 ^ 63) by lia.
  destruct (rb_b regs m0 m X buf len HDI HRG P18 Hw Hbuf Hlen Had) as (R1 & Hms1 & HR1 & R118 & Hadl & Hcrc & Hfr1).
  unfold rbb_pc in Hms1. unfold rb_tcs.
  destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1]; [|destruct (Z.eqb_spec (ds_wrap X) 2) as [W2|W2]].
  - destruct (Hadl W1) as (A10 & A11 & A12 & A1).
    destruct (rb_adl R1 m0 m X buf len (cs_adler (ds_strm X)) bs HDI HR1 Hrd Hlb Hlen Hb1 Hb2 ltac:(lia) (Hcan W1)
                A1 A10 A11 A12)
      as (R2 & m2 & Hms2 & HDI2 & HR2 & B10 & Hag2 & Hgr2 & Hfr2).
    assert (B10' : 0 <= adler32_upd (cs_adler (ds_strm X)) (bZ bs) < 2 ^ 64).
    { pose proof (adler32_model_canon (cs_adler (ds_strm X)) (bZ bs)) as ((Hn0 & Hn1) & _ & _). unfold adler32_upd. lia. }
    destruct (rb_c R2 m0 m2 X buf len _ HDI2 HR2 B10 B10') as (R3 & Hms3 & HDI3 & HR3 & Hfr3).
    destruct (rb_d R3 m0 _ _ buf len HDI3 HR3
                ltac:(rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), R118; reflexivity) Hlen Hbuf
                ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia))
      as (R4 & Hms4 & HDI4 & HR4 & Hfr4).
    lazymatch type of Hms4 with msteps _ _ (mkst _ _ ?M4 _) =>
      assert (HRS4 : RBS M4 regs0)
        by (repeat (apply RBS_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia | lia ]);
            eapply RBS_agree; [exact HRS | exact Hag2 | intros x Hx Hin; cbn in Hin; lia | lia]);
      assert (Hcl4 : cells s6u_segs M4 buf 1 1 len (fun i => bnth bs (Z.to_nat i)))
        by (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]);
            eapply cells_agree_out; [exact Hag2 | intros x Hx Hin; cbn in Hin; lia | cbn; lia | lia | lia | exact Hcl])
    end.
    destruct (rb_e R4 regs0 m0 _ _ buf len r HDI4 HRS4 HR4 P1 Hret ltac:(lia) Hbuf) as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    eexists R5, _. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                           eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [eapply DI_eqst; [exact HDI4 | rewrite ss_ss; reflexivity]|].
    repeat (split; [assumption|]).
    split; [intros x Hx; repeat apply wbytes_grows; apply Hgr2; exact Hx|].
    intros r' Hr'.
    rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr4 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr3 r') by reflexivity.
    rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
  - (* E14c: wrap 2, crc32 *)
    destruct (Hcrc W2) as (A10 & A11 & A12 & A1).
    destruct (rb_crc R1 m0 m X buf len (cs_adler (ds_strm X)) bs HDI HR1 Hrd Hlb Hlen Hb1 Hb2 ltac:(lia) Had
                A1 A10 A11 A12)
      as (R2 & m2 & Hms2 & HDI2 & HR2 & B10 & Hag2 & Hgr2 & Hfr2).
    assert (B10' : 0 <= crc32_upd (cs_adler (ds_strm X)) (bZ bs) < 2 ^ 64).
    { assert (Hb : forall b, In b (bZ bs) -> 0 <= b < 256).
      { intros b Hb. try unfold bZ in Hb. apply in_map_iff in Hb as (x & <- & _).
        pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia. }
      pose proof (crc32_upd_range (cs_adler (ds_strm X)) (bZ bs) Hb). lia. }
    destruct (rb_c2 R2 m0 m2 X buf len _ HDI2 HR2 B10 B10') as (R3 & Hms3 & HDI3 & HR3 & Hfr3).
    destruct (rb_d R3 m0 _ _ buf len HDI3 HR3
                ltac:(rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), R118; reflexivity) Hlen Hbuf
                ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia))
      as (R4 & Hms4 & HDI4 & HR4 & Hfr4).
    lazymatch type of Hms4 with msteps _ _ (mkst _ _ ?M4 _) =>
      assert (HRS4 : RBS M4 regs0)
        by (repeat (apply RBS_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia | lia ]);
            eapply RBS_agree; [exact HRS | exact Hag2 | intros x Hx Hin; cbn in Hin; lia | lia]);
      assert (Hcl4 : cells s6u_segs M4 buf 1 1 len (fun i => bnth bs (Z.to_nat i)))
        by (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]);
            eapply cells_agree_out; [exact Hag2 | intros x Hx Hin; cbn in Hin; lia | cbn; lia | lia | lia | exact Hcl])
    end.
    destruct (rb_e R4 regs0 m0 _ _ buf len r HDI4 HRS4 HR4 P1 Hret ltac:(lia) Hbuf) as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    eexists R5, _. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                           eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [eapply DI_eqst; [exact HDI4 | rewrite ss_ss; reflexivity]|].
    repeat (split; [assumption|]).
    split; [intros x Hx; repeat apply wbytes_grows; apply Hgr2; exact Hx|].
    intros r' Hr'.
    rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr4 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr3 r') by reflexivity.
    rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
  - destruct (rb_d R1 m0 m X buf len HDI HR1 R118 Hlen Hbuf Hni Hnl Hti) as (R4 & Hms4 & HDI4 & HR4 & Hfr4).
    lazymatch type of Hms4 with msteps _ _ (mkst _ _ ?M4 _) =>
      assert (HRS4 : RBS M4 regs0)
        by (repeat (apply RBS_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia | lia ]);
            exact HRS);
      assert (Hcl4 : cells s6u_segs M4 buf 1 1 len (fun i => bnth bs (Z.to_nat i)))
        by (do 2 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]);
            exact Hcl)
    end.
    destruct (rb_e R4 regs0 m0 _ _ buf len r HDI4 HRS4 HR4 P1 Hret ltac:(lia) Hbuf) as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    eexists R5, _. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI4|].
    repeat (split; [assumption|]).
    split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
    intros r' Hr'.
    rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr4 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* read_buf(strm, strm->next_out, size): the whole call                *)
(* ------------------------------------------------------------------ *)

(* the z_stream read_buf leaves behind, without the bytes it copied (read_buf's caller emits them and moves
   next_out / avail_out / total_out) *)
Definition rbx_cs (st : cstrm) (wrap n : Z) : cstrm :=
  let bytes := arr_slice (cs_input st) (cs_next_in st) n in
  let st1 := cset_avail_in st (cs_avail_in st - n) in
  rb_io (if wrap =? 1 then cset_adler st1 (adler32_upd (cs_adler st1) bytes)
         else if wrap =? 2 then cset_adler st1 (crc32_upd (cs_adler st1) bytes) else st1) n.

Lemma call_rbo : forall regs m1 m X size (ra' : word),
  DI m1 m X -> ret_ok ra' -> getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw strm ->
  getr regs 11 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) -> getr regs 12 = zw size ->
  0 <= size < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> rb_n X size <= cs_avail_out (ds_strm X) -> 0 < cs_avail_out (ds_strm X) ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_n X size <= arr_len (cs_input (ds_strm X)) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  let n := rb_n X size in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let bytes := arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n in
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ getr R 10 = zw n /\ getr R 2 = zw SP /\ getr R 1 = ra'
    /\ getr R 8 = getr regs 8 /\ getr R 9 = getr regs 9 /\ getr R 18 = getr regs 18 /\ getr R 19 = getr regs 19
    /\ (forall r : reg, reg_in r RB_CLOB6u = false -> getr R r = getr regs r)
    /\ (n = 0 -> DI m1 M X)
    /\ (n <> 0 -> exists M0,
          DI M0 M (set_strm X (rbx_cs (ds_strm X) (ds_wrap X) n))
          /\ agree_out (DeflKit6u.GDo S p zp ds sp K FR (cs_emit (ds_strm X) bytes)) m1 M0
          /\ cells s6u_segs M (OUTB + olen) 1 1 n
               (fun i => bnth (fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n)) (Z.to_nat i))).
Proof.
  intros regs m1 m X size ra' HDI Hret P1 P2 P10 P11 P12 Hsize Hai Hnao Hao1 Hni Hnl Hw Hcan Had Hti Hib n olen bytes.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  apartF 0%nat 7%nat A07. apartF 6%nat 7%nat A67. apartF 7%nat 8%nat A78. pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO.
  assert (Hbuf : 0 <= OUTB + olen < 2 ^ 63) by (subst olen; lia).
  assert (Hn : 0 <= n <= size /\ n <= cs_avail_in (ds_strm X)) by (subst n; unfold rb_n; destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); lia).
  destruct (rb_a regs m1 m X (OUTB + olen) size HDI P10 P11 P12 P2 Hbuf Hsize Hai Hni Hnl)
    as (R1 & MA & Hms1 & HDIa & HRSa & HRGa & Hregs & Hfr1).
  fold n in Hms1, HDIa, HRGa, Hregs.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - (* nothing to read: straight to the epilogue *)
    rewrite N0 in HRGa.
    destruct (rb_e R1 regs m1 MA X (OUTB + olen) 0 ra' HDIa HRSa HRGa P1 Hret ltac:(lia) Hbuf)
      as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    exists R5, MA. split; [eapply msteps_trans; [exact Hms1 | exact Hms5]|].
    split; [rewrite N0; exact E10|]. repeat (split; [assumption|]).
    split.
    { intros r' Hr'. rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity. }
    split; [intros _; exact HDIa | intros Hc; exfalso; exact (Hc N0)].
  - destruct (Hregs N0) as (A18 & A10 & A11 & A12 & A1).
    set (bs := fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n)) in *.
    assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
    pose proof HDIa as (_ & (_ & _ & _ & _ & ZiA & _ & (_ & _ & HAGa & _ & HGRa) & _) & _).
    unfold zsl_input in ZiA. cbn [ds_strm set_strm cs_input cset_avail_in] in ZiA.
    assert (Hrd : rdn s6u_segs MA (zw (INP + cs_next_in (ds_strm X))) (Z.to_nat n) = Some bs).
    { subst bs. apply (cells_rdn s6u_segs MA INP (arr_len (cs_input (ds_strm X)))); try lia.
      - rewrite Ein in ZiA |- *. exact ZiA.
      - rewrite Ein in *. lia. }
    pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as M7. unfold ZRF in M7. cbn [nth fst snd] in M7.
    destruct (MEMCPY MA R1 (OUTB + olen) (INP + cs_next_in (ds_strm X)) (Z.to_nat n) bs
                ((waddr! (AddrU.f_read_buf + 0x60)) : word) Hrd
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Ein in *; lia) ltac:(rewrite Ein in *; lia)
                ltac:(intros x Hx; apply HGRa; apply M7; subst olen; lia)
                ltac:(apply ret_ok_even; reflexivity) A1 A10 A11 ltac:(rewrite Z2Nat.id by lia; exact A12))
      as (R2 & Hms2 & B10 & Hfr2).
    symex_pc_lit_in Hms2.
    set (M0 := wbytes MA (zw (OUTB + olen)) bs) in *.
    pose proof (DeflKit6u.DI_out_self ROM mem S p zp ds flush ra sp K FR HH m1 MA _ bs HDIa
                  ltac:(rewrite Hlb; cbn; lia)) as HDI0.
    fold M0 in HDI0.
    assert (HRS0 : RBS M0 regs) by (apply RBS_write_other; [exact HRSa | lia | rewrite Hlb; lia | rewrite Hlb; lia | lia]).
    assert (HRG2 : RBREGS R2 (OUTB + olen) n).
    { destruct HRGa as (Q8 & Q9 & Q19 & Q2). unfold RBREGS. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
    assert (Hrd0 : rdn s6u_segs M0 (zw (OUTB + olen)) (length bs) = Some bs).
    { subst M0. pose proof (rdn_wbytes_hit s6u_segs bs MA (zw (OUTB + olen))) as H.
      rewrite u_zw_small in H by lia. apply H. rewrite Hlb. lia. }
    pose proof (memcpy_dst_cells6u MA (OUTB + olen) bs ltac:(lia) ltac:(rewrite Hlb; lia)) as Hcl0. fold M0 in Hcl0.
    rewrite Hlb, Z2Nat.id in Hcl0 by lia.
    destruct (rb_tail R2 regs M0 M0 _ (OUTB + olen) n bs ra' HDI0 HRS0 HRG2
                ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) P1 Hret Hrd0 Hcl0
                ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia) ltac:(subst olen; lia) ltac:(subst olen; lia) ltac:(subst olen; lia)
                ltac:(cbn; exact Hw) ltac:(cbn; exact Hcan) ltac:(cbn; exact Had)
                ltac:(cbn; exact Hni) ltac:(cbn; exact Hnl) ltac:(cbn; exact Hti))
      as (R5 & M5 & Hms5 & HDI5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hcl5 & Hgr5 & Hfr5).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms5]|].
    repeat (split; [assumption|]).
    split.
    { intros r' Hr'. rewrite (Hfr5 r') by exact Hr'.
      rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity. }
    split; [intros Hc; exfalso; exact (N0 Hc)|].
    intros _. exists M0.
    assert (EbZ : bZ bs = bytes).
    { subst bs bytes. unfold arr_slice. apply bZ_fbytes_slice. intros i Hi. apply Hib. rewrite Z2Nat.id in Hi by lia. lia. }
    split.
    { eapply DI_eqst; [exact HDI5|]. rewrite ss_ss. unfold rb_tcs, rbx_cs. rewrite EbZ. reflexivity. }
    split.
    { assert (El : Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) bytes))) = olen + n).
      { subst olen bytes. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev.
        unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      subst M0. apply agree_out_wbytes; [| lia | rewrite Hlb; lia |].
      - eapply agree_out_weaken; [exact HAGa|]. unfold DeflKit6u.GDo. cbn [in_franges ds_strm set_strm cs_out_rev cset_avail_in].
        rewrite El. fold olen. intros x Hx. clear - Hx Hn; lia.
      - unfold DeflKit6u.GDo. rewrite El. do 7 apply sub_franges_later. apply sub_franges_here; rewrite ?Hlb; lia. }
    exact Hcl5.
Qed.

(* ------------------------------------------------------------------ *)
(* read_buf(strm, window + off, size): the copy into the window keeps DI *)
(* ------------------------------------------------------------------ *)

Lemma DI_st_window : forall m1 m X off n,
  DI m1 m X -> 0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + n <= arr_len (cs_input (ds_strm X)) ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  let bs := fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n) in
  let bytes := arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n in
  DI m1 (wbytes m (zw (W + off)) bs) (set_window X (arr_upd (ds_window X) off bytes)).
Proof.
  intros m1 m X off n HDI Hoff Hn Hon Hni Hnl Hib bs bytes.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. apartF 2%nat 3%nat A23. apartF 2%nat 4%nat A24.
  apartF 2%nat 6%nat A26. apartF 2%nat 7%nat A27. apartF 2%nat 8%nat A28. apartF 0%nat 2%nat A02.
  pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as M2. unfold ZRF in M2. cbn [nth fst snd] in M2.
  split.
  { apply (DeflKit6u.BR_st_far _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HB | lia | lia | lia | lia |].
    intros x Hx. apply in_Fd. lia. }
  split; [| dsred; exact HS3].
  dsred. unfold DeflKit6u.RZ.
  pose proof Hnl as Hnl0. rewrite Ein in Hnl0.
  split.
  { rewrite arr_len_upd, Lw.
    pose proof (cells_wbytes_bytes s6u_segs m W (2 * ws) (arr_get (ds_window X)) off bs ltac:(rewrite <- Lw; exact Cw)
                  ltac:(lia) ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst bytes.
    rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Lw, Hlb, arr_slice_length.
    destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat n))), (Z.ltb_spec i (off + Z.max 0 n)),
      (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
    subst bs. rewrite fbytes_nth by (try lia; intros j Hj; apply Hib; lia).
    unfold arr_slice. rewrite arr_slice_nat_nth by lia. f_equal; lia. }
  split; [apply cells_write_other; rewrite ?Hlb; [exact Cp | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply cells_write_other; rewrite ?Hlb; [exact Ch | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply zsl_scalars_frame; rewrite ?Hlb; unfold zsl_SIZE; [exact Zs | lia | lia | lia | lia | lia]|].
  split; [unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; rewrite ?Hlb; [exact Zi | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [unfold zsl_outA6u in *; apply cells_write_other; rewrite ?Hlb; [exact Zo | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split.
  { apply (DeflKit6u.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HM | lia | lia | | lia |].
    - unfold DeflKit6u.GDo. apply sub_franges_later. apply sub_franges_later. apply sub_franges_here; lia.
    - intros x Hx. apply HGR. apply M2. lia. }
  unfold DeflKit6u.CST in *. rewrite arr_len_upd. exact HC.
Qed.

(* the model's read_buf into the window, for wrap 0 / 1 / 2 *)
Lemma read_buf_win_eq : forall X off size,
  0 <= ds_wrap X <= 2 ->
  read_buf X (RB_window off) size =
  (if rb_n X size =? 0 then X
   else set_strm (set_window X (arr_upd (ds_window X) off (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) (rb_n X size))))
          (rbx_cs (ds_strm X) (ds_wrap X) (rb_n X size)),
   rb_n X size).
Proof.
  intros X off size Hw. unfold read_buf, rb_n, rbx_cs, rb_io. cbv zeta.
  destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); destruct (_ =? 0) eqn:E; [rewrite Z.eqb_eq in E; rewrite E; reflexivity | |
    rewrite Z.eqb_eq in E; rewrite E; reflexivity |];
    (destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1];
     [ dsred; rewrite W1; reflexivity
     | dsred; destruct (Z.eqb_spec (ds_wrap X) 1); [lia|]; destruct (Z.eqb_spec (ds_wrap X) 2); reflexivity ]).
Qed.

Lemma sws_sw : forall X a w b, set_strm (set_window (set_strm X a) w) b = set_strm (set_window X w) b.
Proof. intros [] a w b. reflexivity. Qed.

Lemma call_rbw : forall regs m1 m X off size (ra' : word),
  DI m1 m X -> ret_ok ra' -> getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw strm ->
  getr regs 11 = zw (W + off) -> getr regs 12 = zw size ->
  0 <= size < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= off < 2 * ws -> off + rb_n X size <= 2 * ws ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_n X size <= arr_len (cs_input (ds_strm X)) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DI m1 M (fst (read_buf X (RB_window off) size)) /\ getr R 10 = zw (snd (read_buf X (RB_window off) size))
    /\ getr R 2 = zw SP /\ getr R 1 = ra'
    /\ getr R 8 = getr regs 8 /\ getr R 9 = getr regs 9 /\ getr R 18 = getr regs 18 /\ getr R 19 = getr regs 19
    /\ (forall r : reg, reg_in r RB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X off size ra' HDI Hret P1 P2 P10 P11 P12 Hsize Hai Hoff Hon Hni Hnl Hw Hcan Had Hti Hib.
  rewrite (read_buf_win_eq X off size Hw). cbn [fst snd].
  set (n := rb_n X size) in *.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  apartF 0%nat 2%nat A02. apartF 2%nat 6%nat A26. apartF 2%nat 8%nat A28.
  assert (Hbuf : 0 <= W + off < 2 ^ 63) by lia.
  assert (Hn : 0 <= n <= size /\ n <= cs_avail_in (ds_strm X)) by (subst n; unfold rb_n; destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); lia).
  destruct (rb_a regs m1 m X (W + off) size HDI P10 P11 P12 P2 Hbuf Hsize Hai Hni Hnl)
    as (R1 & MA & Hms1 & HDIa & HRSa & HRGa & Hregs & Hfr1).
  fold n in Hms1, HDIa, HRGa, Hregs.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - rewrite N0 in HRGa.
    destruct (rb_e R1 regs m1 MA X (W + off) 0 ra' HDIa HRSa HRGa P1 Hret ltac:(lia) Hbuf)
      as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    exists R5, MA. split; [eapply msteps_trans; [exact Hms1 | exact Hms5]|].
    split; [exact HDIa|]. split; [rewrite N0; exact E10|]. repeat (split; [assumption|]).
    intros r' Hr'. rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
  - destruct (Hregs N0) as (A18 & A10 & A11 & A12 & A1).
    set (bs := fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n)) in *.
    assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
    pose proof HDIa as (_ & (_ & _ & _ & _ & ZiA & _ & (_ & _ & _ & _ & HGRa) & _) & _).
    unfold zsl_input in ZiA. cbn [ds_strm set_strm cs_input cset_avail_in] in ZiA.
    assert (Hrd : rdn s6u_segs MA (zw (INP + cs_next_in (ds_strm X))) (Z.to_nat n) = Some bs).
    { subst bs. apply (cells_rdn s6u_segs MA INP (arr_len (cs_input (ds_strm X)))); try lia.
      - rewrite Ein in ZiA |- *. exact ZiA.
      - rewrite Ein in *. lia. }
    pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as M2. unfold ZRF in M2. cbn [nth fst snd] in M2.
    destruct (MEMCPY MA R1 (W + off) (INP + cs_next_in (ds_strm X)) (Z.to_nat n) bs
                ((waddr! (AddrU.f_read_buf + 0x60)) : word) Hrd
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Ein in *; lia) ltac:(rewrite Ein in *; lia)
                ltac:(intros x Hx; apply HGRa; apply M2; lia)
                ltac:(apply ret_ok_even; reflexivity) A1 A10 A11 ltac:(rewrite Z2Nat.id by lia; exact A12))
      as (R2 & Hms2 & B10 & Hfr2).
    symex_pc_lit_in Hms2.
    pose proof (DI_st_window m1 MA (set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n))) off n HDIa
                  ltac:(lia) ltac:(lia) ltac:(lia) Hni Hnl Hib) as HDI0.
    cbv zeta in HDI0. fold bs in HDI0.
    set (M0 := wbytes MA (zw (W + off)) bs) in *.
    assert (HRS0 : RBS M0 regs) by (apply RBS_write_other; [exact HRSa | lia | rewrite Hlb; lia | rewrite Hlb; lia | lia]).
    assert (HRG2 : RBREGS R2 (W + off) n).
    { destruct HRGa as (Q8 & Q9 & Q19 & Q2). unfold RBREGS. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
    assert (Hrd0 : rdn s6u_segs M0 (zw (W + off)) (length bs) = Some bs).
    { subst M0. pose proof (rdn_wbytes_hit s6u_segs bs MA (zw (W + off))) as H.
      rewrite u_zw_small in H by lia. apply H. rewrite Hlb. lia. }
    pose proof (memcpy_dst_cells6u MA (W + off) bs ltac:(lia) ltac:(rewrite Hlb; lia)) as Hcl0. fold M0 in Hcl0.
    rewrite Hlb, Z2Nat.id in Hcl0 by lia.
    destruct (rb_tail R2 regs m1 M0 _ (W + off) n bs ra' HDI0 HRS0 HRG2
                ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) P1 Hret Hrd0 Hcl0
                ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(cbn; exact Hw) ltac:(cbn; exact Hcan) ltac:(cbn; exact Had)
                ltac:(cbn; exact Hni) ltac:(cbn; exact Hnl) ltac:(cbn; exact Hti))
      as (R5 & M5 & Hms5 & HDI5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hcl5 & Hgr5 & Hfr5).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms5]|].
    assert (EbZ : bZ bs = arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n).
    { subst bs. unfold arr_slice. apply bZ_fbytes_slice. intros i Hi. apply Hib. rewrite Z2Nat.id in Hi by lia. lia. }
    split.
    { eapply DI_eqst; [exact HDI5|]. rewrite sws_sw. unfold rb_tcs, rbx_cs. rewrite EbZ. reflexivity. }
    repeat (split; [assumption|]).
    intros r' Hr'. rewrite (Hfr5 r') by exact Hr'.
    rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
Qed.

End Walk.
End FXG.
