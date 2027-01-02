(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 b92baf7759fccc43270a487135389588 *)
(* pc-inflate            (ASan deflate(), census rows 6 / 7 / 9;           item 2): the three test-and-branch stage
   cases of deflate()'s header part, stg_id, no store. Against DeflStgA r2 and DeflChainA's ST_EX0 / ST_EXT / ST_HT (the
   premises as DeflTopA.dparts_at states them). Template: unit-d's DGzA_1.gz0_stg. NEW.
   zlib 1.4 (mmap-port           ; a14.dis, deflate        , frame 336;        's DeflStgA         ):
   - D_EX (+0x10fc): `li a2,69; bne a0,a2,+0x149c`, a0 = the status the stage before left; status <> 69 -> +0x149c
     `ld a0,176(sp)` (shadow of S + 8) -> D_HT (+0x14a0); status = 69 falls through to D_EXB (+0x1104).
   - D_HT (+0x14a0): the status's shadow byte test (`lb a0,0(a0); beqz a0,..`), `ld a0,184(sp)` (S + 8), the status
     load `lw a0,0(a0)`, then `beq 103 -> +0x1f40; beq 91 -> +0x1abc; ld s5,32(sp); bne 73 -> +0x2108;
     j +0x1620`. 1.3.1: +0x10ec / +0x14ac, S + 8 in s1 and its shadow in s10. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*             speed edition:      step 3, LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DExHtA () := KReplay.lz_vm "#$VcC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}p3AFDK!swo5dstgA03!ttp5dregA!y925Logic3and00C!sA8not!sZ82eq!z//!|/4Z00C!z'r9ds!y~$us!t$s;EXTRA_STATE!w;lPreA5P_ST!w;92ex00I9!t;ULibA5ExecF7mstepsF!}-i6Segs6a8s6a_segsC8!w'UPropExec4mkst!z}p7dstg_pc!u`n7s6a_romC!#65:3snd!t>g!z&$ChainA_M6stg_id!v;qpc_epiA!#44v5C!zbU2E16MemRel9!s7$_outK!w+;4list02!#:[;4prod00K!sFA1C56Stdlib6ZArith6BinInt1Z3sub!yLhFrameA8fak!uG$!szn;fk_keep!vFF1!zl=fst!}j`getrK!#?LC!#@a=1Z!#@Z-!#5B,4True01!vPg:!#>\%A6a4AF!#=`q5FRMSD!{WY:SymEx2Expr2zwI!u}=0!u%p4SPLD!|J=bool!t@sdhdrK!t@A1!#55pSPLD176!u=r144!tuv!s{i!#G'+<region_facts!#5;;2le!#5W<pow!}k@!#6:=add!tB>t!|9Y8DSLayout8p_window!tO=mul!#Dvvw_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_out!zV<6of_nat!#<{;6length!vIs:cs_out_rev!t%s7ds!vW%!zFscs_avail!vn$!w\a5zp_in!tpf6ZIface7arr_len!ujs8cs_inp!#DRh!#8Y+5dsh_K!#A|q6dka_fr!txq9dsh_flush!t|whiC;!s|a7!yf%A:HIGHMEM_LO!#LU_4cell!#AJ;3nat!#G@3!sE2!#<r=divC!#He?4BvWf!#Z]77and_ind!#W$8or!#aj3!s@%5False!#N23!#[@+1K!sw;1C4!u>&5Lists4List2In!#BHpdreg_of!tT<!w3-!tU%7ListDef6Forall02I!x]Y!#I[$8sidecond00C!snac_deno!#5nY9!sl%Tac3mkE!#P#<app!t/c6NoVals!smc2F0!uadF0'K!x'i1K!#l{?5Instr;branch_!sX$2K!#P&b4expr!snl1!v$j5!t^j3!snj:!#T2ded!z$c=symex_read_le!#6^78eq_ind_r!#DW<modulo!sF<9mod_small!sI<7div_mo!#NG<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'I!#8B&9micr!sP$:ZM!s1';!tV%!wH$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#^EA3!t6K5!sOK7!vVN1!#[V<list!wJ86VarMap1t!u28!sD,1!sD@2I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eK!#A'4!u|-uni!t\?4ki!#8l$!t|D4K!t|L1!yh>5PE!#7t$!stC3Op205K!uOA1!sF<!#~F&2!uQF5!t[I3!uME!t<G7!t<I!vcF!t_F5!sIE7!yr<8B!u&&!sH6!}G-CZ!sT$Checker_sound!sXA=!sX0!sR6!|W&4find!#lW^3rdn!y9D1!$/O:?!s<26BvBase=bytes_le_to_Z!#HMB1!#G]_9scs!#G^h=!t^%_of_rev!#Jm73and!t~[!t7,7pins_okI!#AVh!#5Q69SatDivModCZ_div_nonneg!s,&!#>T;>pow_pos!sNC:pow!sJ&!~-F!}<F4!#Cjdvv!w^c8vb_goals!#8{;3nat0!#K|c8f!t6&!y_drg!so$!#Qv_6!#mj$00K!slg1!#rkA2!~K`7flat_ok!sk`6sok!sj\!x4-!wC&!x4W!$1-,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs!v=\!sl'8run_accs!yk`3cfg01!{D`5aview!}je;entry!$@%$!v9a<symexF!#>D$!v=`9sym!$Ac%!vCa6s!uT$!$99W!t]8!#^H`3run!$>L=N00!#d1@;bv_unsigned!sPA5bv_eq!#4A`regs!#4Ad_reg!#8^c6reg!#3RX!#9M0chang!#Y&d7sr_pins!v9`5sr_id!v|ainv!whc4s_pc!sh`9mem!#F#^!v-+_log!#kS9x!#Gs[!#ny$>!s7$!#yL%fl!#knf7KeepA6a>!$:2$f!sN%A!#_$75proj1!sA=2!#o>8f_equal!sC86!#_{$!#`?;tra!z_b6sr_ge!$Ewp:dstg_stmtA".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 (LiaFastL ed.4: liafast_deps keeps the Section dependencies) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*      step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* D_EX's stops: its two exits (D_EXB, D_HT) and the epilogue *)
Definition dxCA : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x1104)); (addr! (AddrA.f_deflate + 0x14a0)); (addr! (AddrA.f_deflate + 0x29d0))] [].

(* D_HT's stops: its four exits (HCRC, COMMENT, NAME, the block part) and the epilogue *)
Definition dhCA : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x1f40)); (addr! (AddrA.f_deflate + 0x1abc)); (addr! (AddrA.f_deflate + 0x1620));
       (addr! (AddrA.f_deflate + 0x2108)); (addr! (AddrA.f_deflate + 0x29d0))] [].

Definition dxVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 336).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).

Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).
Let FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := ltac:(eapply FRiD; eassumption).
Let FRs : rng RNG S 5968 := ltac:(eapply FRsD; eassumption).
Let FRp : rng RNG (p_pending_buf p) (ds_lit_bufsize ds * 4) := ltac:(eapply FRpD; eassumption).
Let FRz : rng RNG strm 112 := ltac:(eapply FRzD; eassumption).
Let FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) :=
  ltac:(eapply FRsdD; eassumption).
Let FRpd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
             ((p_pending_buf p + ds_lit_bufsize ds * 4 - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1) :=
  ltac:(eapply FRpdD; eassumption).
Let FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1) :=
  ltac:(eapply FRzdD; eassumption).
Let FRis : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := ltac:(eapply FRisD; eassumption).

(*             (C5 relabel): r2's shadow bounds are shadow_of terms over AddrA numerals (11-15 had literals); lia
   cannot read the Z.shiftr inside shadow_of, so each closed term is computed first *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
(*            's                 (    , proof only; applied here by            ): keep only the Z-arithmetic facts
   before a whole-context Z.div_mod_to_equations (           's Ltac profile: 72 percent of InitBlk6a's run-320 sentence
   was that tactic generalizing every division in the context). The 11-15 tactics stay as the fallback of each first [..]. *)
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
Local Ltac div_lia0 :=
  shadow_num;
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc ].

Local Ltac run_gen cfg0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dxVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in cfg0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* the registers at an entry, one In fact each *)
Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.

(* the post of a walk with no store: the memories, DI, the frame and the heap as at the entry; the next entry's
   registers are the entry's where the walk does not write them, else the run's value (zlib 1.4: D_EX loads a0 =
   shadow(S + 8) from SP + 176 for D_HT, D_HT loads s5 = S + 76 from SP + 32 on its way to NAME / the block part).
   AFD's frame conjunct at 1.4 is (dhdr -> SPLD176) /\ (d144 -> SPLD144); both hold at D_EX and D_HT *)
Local Ltac post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms :=
  lazymatch goal with |- exists R M m1', _ =>
  lazymatch type of Hms with mstepsF _ _ _ (mkst ?R _ ?M _) =>
  lazymatch type of HDI with DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 _ _ =>
    exists R, M, m1;
    split; [exact Hms|];
    split; [apply agree_out_refl|];
    split; [apply KeepA6a.keep_of_agreeA; apply agree_out_refl|];
    split; [exact HDI|];
    split; [rewrite (Hfr 3%bv eq_refl); reflexivity|]; split; [rewrite (Hfr 4%bv eq_refl); reflexivity|];
    split; [|split; [|exact I]];
    [ split; [exact HAF|]; split; [exact HFRM|]; split; [exact HSPL|];
      split; [split; intros _; [apply (proj1 H176) | apply (proj2 H176)]; reflexivity|];
      exact HHP
    | let r := fresh "r" in let v := fresh "v" in let Hin := fresh "Hin" in
      intros r v Hin; cbn [dreg_of app In] in Hin;
      repeat (destruct Hin as [Hin|Hin];
        [injection Hin as <- <-;
         lazymatch goal with |- getr _ ?c = _ =>
           first [ rewrite (Hfr c eq_refl); apply HREG; cbn [dreg_of app In];
                   (*             speed (   ): tauto over a cleared context first (99 % of post_nostore was tauto over
                      the whole walk context), the 11-15 full-context tauto as the fallback *)
                   first [ (let X := fresh "X" in pose proof I as X; clear - X; tauto) | tauto ]
                 | let Ax := fresh "Ax" in symex_reg HR c as Ax; rewrite Ax;
                   rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ] end |]);
      destruct Hin ]
  end end end.

(* a spill read whose value is a shadow address: its bound goes through the division (DStA6a_X's spill_rd) *)
Local Ltac spill_rdD :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.

(* SPLD's thirteen cells (zlib 1.4, DeflStgA's order) *)
Local Ltac open_spld HSPL :=
  let L96 := fresh "L96" in let L104 := fresh "L104" in let L112 := fresh "L112" in let L120 := fresh "L120" in
  let L160 := fresh "L160" in let L168 := fresh "L168" in let L176 := fresh "L176" in let L184 := fresh "L184" in
  let L192 := fresh "L192" in let L200 := fresh "L200" in let L208 := fresh "L208" in let L216 := fresh "L216" in
  let L224 := fresh "L224" in
  pose proof HSPL as (L96 & L104 & L112 & L120 & L160 & L168 & L176 & L184 & L192 & L200 & L208 & L216 & L224);
  unfold cell in L96, L104, L112, L120, L160, L168, L176, L184, L192, L200, L208, L216, L224.

(** * D_EX, status <> 69: the EXTRA test jumps to the header tests; zlib 1.4: through +0x149c, which loads a0 =
    shadow(S + 8) from SP + 176 for D_HT (+0x14a0) *)
Lemma ex0_stg : STMT D_EX (fun X => ds_status X <> EXTRA_STATE /\ P_STA X) stg_id (fun _ => D_HT) (fun _ _ => True).
Proof.
  ltac2:(KReplay.run1z (kr_t_DExHtA ()) [] "#0;\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1=Q1<g003LS1>Q!sv&!sX&?O1pB1000S1@Q1@g003nS1Ag005NS1Bp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006_S1Cf2f1f0O<g0086S1D!sY75flush!sa&3RNGp,1Kp,6AHEAPap,1Lp,2stp,2LBg009GS1Ef2f4O?g00:\S1F!s|,!sr-Q!sL$6O7g00;oS1Gg00<JS1Hg00<cS1Ig00==S1Jg00=[S1Kf3O1g00?5S1LO!s2%@QS1Mf3O1O2Q1GQ1HQ1IQ1JQ1Kf4O1Q!sN%Q1Mf4!sU$AdS1NQ!w#&NQ!v_$!s/-Gg00B>S1Og00CFS1P!ue%g00DZS1Qp,2fxf<g00E[S1RQ1EO1f9g00G0S1SO5Q!sI'2Q1>!tT$<g00HCS1TQ1A!s:%!tU$H`S1Uf8O1O3S1Vg00J8S1WQ1Rg00KMS1XO1i201xi211zn10112000021012100f1Q1SO5O4!u$%LbS1Yg00MiS1Zg00NIS1[!tM$JO2S1\g00NiS1]!s9%g00OIS1^!wI&CO2S1_Q1CO4S1`g00OfS1!xB$!tl%bf:f0O3!t8%Q:S1cQ1ZQ1\Q!sS$RQS1dQ1\O1S1eO3S1f!xs$!sZ$4!wW$!zNKQ1Cf0f1g00S1S1g!vN-Q!vI,hO<!s{$I!vx%SNS1if2g00TOS1jQ!}6$U2S1kQ11!||+lg00UPS1mO3S1nO2S1oQ1if<Q1nO2!uP$!sw%Q1if2Q!sm$Q1kQ!}\%pQ!s^%qO2S1r!s^&q!s^%>Q1Jp-0Q1V!v<%UlS1s!uYB2O8S1t!sV%W@S1u!sD$f2f<!tX$!|c2!|z%!|i'f2O5!t|03!t|-!#3d+v!u%&wO2g00XSS1xQ1_O1S1yO3!sc<4O1S1zO1S1{!sf&|O2Q1xf0O1O3O2O2S1}O2!|u&!#3,cQ1Xf1f;O?!su$!~~;XQ1hf2O7g00YWS1~O2O2i222rc!{{/112200O2!s$,i233m1'pB0123O2i241M!s3$4O2i251R!s3$5O2f0!#39/6!#39/7O1!tl$!xBC9O8!sN$!x:&9f;!|>'Z3S20!uR8f9!x:&GQ1Ig00[ES21g00[eS22Q1EO1g00]7S23O3S24g00]WS25!sr%2spf:O3!#8T$Q1IQ!sa$^lS26!sa$Q!s\%7g00`>S28!u2&!s\/O2!z%A9O5!vi%Q!#6-?Q1OQ!#5|&!#5T'@Q!#5r&=Q!#5m2RQ1XO1!#4o%S29!#3+%YQ1bf>!#3o%Q1cQ!#3O&>!#3OZf<!#32,Q!~Q%@!~Q$S2:!~T0r!sA&qO2S2!x%%!{Gl?!{GCf<f2O7Q!{A%!s$/!zz'!zu'!zp+6!zOE;!zO1<f>!uL%!zJ;<!zJ+24Q!y{/=!y{+27Q!y^/=!y^K<!y^,!t_,=f?!t_A=!t_;>!t_;>!t_K=!t_%!{=VD!{=+A!{=%!z|1B!z|6B!z|\@!z|5D!#:O4r!s>&q!s>+!zvjC!zvD@!zvS0!xm+?fA!xmA@!xm;A!xm;A!xmK@!xm'!tL=A!tL;B!tL;B!tLKAO5!z9XH!z9+E!z97F!z96F!z9\D!z95H!z9:H!z9vG!z9DD!z9U!xZ;C!xZ;E!xZ;E!xZKD!xZ%!t'7F!t';F!t'KEO5!y]VL!y]+I!y]7J!y]6J!y]\H!y]5L!y]:L!y]vK!y]DH!#4pU!x94H!x9;H!x9KHO5g00aS!v}C!u4+ra!w2/p,2H!w1'Gg00bnS2<!v<%2spO2S2=Q2<!s3$g00cJS2>Q1vQ!#M9%!s%/!#J]$2?O1S2@O1S2AO1S2BO1O2S2CO2S2DO2S2E!{:'<g00cgS2!w$$O2S2!s:&dES2Hp,1S!#Jy&!s%+1!s+11!#K<$2IO1S2JO1S2KO1!s$1S2LO2S2MQ!tO%NO2S2O!ub+dbS2PQ2Fg00e>S2Qp,1p!t}%RQ2<Q2HQ!s:'g00fFS2SQ1vg00fc!vr$!sQ%TO2!t+&UO2S2V!uU+!t#%h=S2W!t#,X!t#'!s:&Q!sf-YO2S2Z!sf2iCS2[!sf,\!sf'!s:&Q!tb'jI!tb+!sw+]O2S2^!sw2kfS2_!sw,`!sw'_!sw+g00m3!st&Q1pO2O2S2a!sz&bO2S2c!sz2nRS2d!sz,e!sz'!s:&!x732?!wd'fO1S2gO1S2hO2S2i!t3&jO2S2k!t32oXS2l!{8$!t4%m!t4'!s;'Q2Hg010^S2ng011>S2oQ1Jg011^g0139S2p!vB'1O2O1g014QQ!s;1!vY'qO2S2r!tM-15nS2s!tM-tQ2P!tM$!s;'g0173!t?%8E!s}:uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}!#?I%EQ2}!#7OUQ!#7O'N!#7O6O!#7O5O!#7O[M!#7O4Q!#7O9Q!#7OuP!#7OCM!#>-U!w?%GQ2OQ2|!wHVU!wH+R!wH7S!wH6S!wH\Q!wH5U!wH:U!wHvT!wHDQ!wHV!w?%GQ2VQ2{!wHVY!wH+V!wH7W!wH6W!wH\U!wH5Y!wH:Y!wHvX!wHDU!wHV!w?%GQ2ZQ2z!wHV]!wH+Z!wH7[!wH6[!wH\Y!wH5]!wH:]!wHv\!wHDY!wHV!w?%GQ2^Q2y!wHVa!wH+^!wH7_!wH6_!wH\]!wH5a!wH:a!wHv`!wHD]!wHV!w?%GQ2cQ2x!wHVe!wH+b!wH7c!wH6c!wH\a!wH5e!wH:e!wHvd!wHDa!wHV!w?%GQ2kQ2w!wHVi!wH+f!wH7g!wH6g!wH\e!wH5i!wH:i!wHvh!wHDe!wHV!w?%GQ2rQ2v!wHVm!wH+j!wH7k!wH6k!wH\i!wH5m!wH:m!wHvl!wHDi!wHVrQ2vg019^p!#U;c2<Q2FQ1CO2Q2<!sA$1KO2O2g01;2!t,^AO<Q2P!sw+g01<H!t|j!sO'O2S2~Q2<!s6'Q1k!#UX$30O2S31!tD$=`!u;b!tD$g01?6Q!$$s%!uH%S32!vR$!x7%!#XT-2J!#OL&S33O2fZ!#ae;nO5Q1Gg01@IS34Q1PfoQ2HQ1_!#X932!#YI,35O1S36O1S37!s7%8O1O2S39g01AKS3:Q!s%7g01AjS3;!sY%<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3B!#SB$BIS3C!#Th38O1S3DO2S3E!un'lO2S3FO2!u-7!s%A1!s%?2B!#Z_2!s$GS3GO2S3H!#eb$!vv>1Q!vi%IO1S3!w{$S3K!vi%LQ3BQ3E!si72hO2S3MQ!vC$Q!v>$p!#]40!u5%7O1S3NO1S3O!t%%P!t%%QQ!vH$!ts%R!tsC2@!uO+2S3SQ3Bp,!#{K$!uQ@2Q1zO1S3TO1S3U!sg,V!sg$!|N&!v>E!sk%W!vv'X!sk%Y!ur/!y203!uk$ZO2S3[!u]/\!u#F2!wM$]!x4,^O2S3_!w-4!z9%`!t,/a!t,@!#a=&S3bO2S3c!xI$`!sY=!|]$!u_$d!xS7!vm$2S3e!tP/f!z'G!}i$g!x>/h!tZ$e!tZ>K!sQ'i!tZ&!}A09!sB%j!tLG!v}$k!tL/l!uU,3j!uD/mO5!ss82g!sa'n!sa$!#`r&5!#:[2!s$%!#>ZUv!#>Z's!#>Z6t!#>Z5t!#>Z[r!#>Z4v!#>Z9v!#>Zuu!#>ZCr!#>ZT!w}%qQ39!yq$!#5[/rQ!#5-6rQ!#4{$!#4:0rQ!#3s7rQ!#3I;rQ!~w%!~K1rQ!}y%!}Z1rQ!}=7rQ!}$%!|\1rQ!|57rQ!{x%!{b1rQ!{;%!{$-rQ!zkK!sk's!vE8s!vE8s!vE9s!vE=s!vE8s!vE8s!vE8s!vE8s!vE8s!vE8s!vE5s!vEH!~0Vz!~0+w!~07x!~06x!~0\v!~05z!~0:z!~0vy!~0Dv!~0[u!zS8v!zS8v!zS9v!zS=v!zS8v!zS8v!zS8v!zS8v!zS8v!zS8v!zS5v!zSJ!si'w!v,8w!v,9w!v,=w!v,8w!v,8w!v,8w!v,8w!v,8w!v,8w!v,5w!v,F!}XV~!}X+{!}X7|!}X6|!}X\z!}X5~!}X:~!}Xv}!}XDz!}X[y!z;8z!z;9z!z;=z!z;8z!z;8z!z;8z!z;8z!z;8z!z;8z!z;5z!z;H!sg'{!um9{!um={!um8{!um8{!um8{!um8{!um8{!um8{!um5{!umD!}$Up+01C!}''p+01@!}-6p+01A!}15!s='!}4Y~!}44!tZ&!}77!sA&!}:sp+01B!}=D~!}=[}!z89~!z8=~!z88~!z88~!z88~!z88~!z88~!z88~!z85~!z8F!se&!yZ%!uW;!sD&!uZ5!s?&!u]5!s?&!u`5!s?&!uc5!s?&!uf5!s?&!ui5!s?&!ul2!s<&!uo@!}#YG!}#/D!}#:E!}#9E!}#[!|Q$!}&8G!}&=G!}&yF!}&C!t{$!},Zp+01B!z@@C!z@;C!z@;C!z@;C!z@;C!z@;C!z@;C!z@8C!z@D!si-D!uO;D!uO;D!uO;D!uO;D!uO;D!uO;D!uO8D!uO@!|gYK!|g/H!|g:I!|g9I!|g_G!|g8K!|g=K!|gyJ!|gGG!|g^F!yx;G!yx;G!yx;G!yx;G!yx;G!yx;G!yx8G!yxB!sg-H!u4;H!u4;H!u4;H!u4;H!u4;H!u48H!u4>!|+YO!|+/L!|+:M!|+9M!|+_K!|+8O!|+=O!|+yN!|+GK!|+^J!y];K!y];K!y];K!y];K!y];K!y]8K!y]@!se-L!tq;L!tq;L!tq;L!tq;L!tq8L!tq<!{NYS!{N/P!{N:Q!{N9Q!{N_O!{N8S!{N=S!{NyR!{NGO!{N^N!yB;O!yB;O!yB;O!yB;O!yB8O!yB>!sc-P!tV;P!tV;P!tV;P!tV8P!tV:!zpYW!zp/T!zp:U!zp9U!zp_S!zp8W!zp=W!zpyV!zpGS!zp^R!y#;S!y#;S!y#;S!y#8S!y#<!sa-T!t;;T!t;;T!t;8T!t;8!z:Y[!z:/X!z::Y!z:9Y!z:_W!z:8[!z:=[!z:yZ!z:GW!z:^V!xd;W!xd;W!xd8W!xd:!s_-X!sx;X!sx8X!sx6!y\Y_!y\/\!y\:]!y\9]!y\_[!y\8_!y\=_!y\y^!y\G[!y\^Z!xI;[!xI8[!xI8!s]-\!s]8\!s]4!x~Yc!x~/`!x~:a!x~9a!x~__!x~8c!x~=c!x~yb!x~G_!x~^^!x-8_!x-4!xD%!%?w%vQ1mg01BfS3o!s7%O2dO3Q16Q15O1S3peS3q!$DL&!$7_&X!$9i$rO2S3sg01CIS3t!$x=1!x#$!$x#&S3u!$xC1!sE0g01CfS3v!wQ$[Q3p!%Gu$3wQ1]!s4%Q1wQ1_O4S3x!s:03sO4S3yO3S3zQ!sg%!s\0!%BU,!$@>${O1!%BR$3|Q3GO4S3}Q!sf%~!sf?3kO1S40!sa%41p,1SO4S42!sb%43!sb@I!tB'44!wN,4S45!sd&6!sd<3D!s_&7!$?z82fO1S48O2S49!$;',4:O4S4;!t,&<!tk@J!tk+=Q3jO4S4>!s^&?!s^?2!s^,@Q49O4S4A!s^&B!t>@g!s^+CQ3eO4S4D!s^&E!s^@]!s^+FQ3fO4S4G!s^&H!v]=Z!sY&IQ3[O4S4J!sY&K!sY7|Q1K!#38$1O4!sO$!uw@!xD,L!#g}'4S4M!s`D3W!s`+NQ3QO4S4O!s[EO!s[+P!$C7&!xg%!sg$R!sg$g01D@S4S!#3;$S4T!#3N2!s$%Q!}D8b!}c+4UQ3t!$SD&!v1$aO1O2S4VQ2P!s8,!$P#+2A!sF%WO2Q3vQ!}A%!|_%!|%%!{I%!zH%!yn%!y<%!xb%!x0%!w[Aa!|A%X!vG%!uP<!tq/bO1Q4WO2S4Y!uF$=Q2D!tm{c!tm%Z!tmB!tR&tQ2GQ2N!t[{e!t[%[!t[C!tR%tQ2RQ2U!t[{g!t[%\!t[C!tR%tQ2XQ2Y!t[{i!t[%]!t[C!tR%tQ2\Q2]!t[{k!t[%^!t[C!tR%tQ2`Q2b!t[{m!t[%_!t[C!tR%tQ2eQ2j!t[{o!t[%`!t[C!tR%tQ2mQ2q!t[z21!t[%a!t[C!tR%tQ2tQ2u!t[{3!t[%b!t[C!tR%!#7k&3rO2S4cQ2<Q3rp!$`q$4d!tr{5!tr%e!#7QBcQ4d!tr$~Q31!t[{7!t[%f!vOC!tR%!vO$!$`vp!s%6!sk8:!$Wd'!$Zo$4g!s71!s$US4hQ32O2S4iQ33!w#{9!w#%j!x\CiQ33g01D]S4kQ21Q23O2S4lQ24fLf0O1i263H27pB2126S4m!#Jj12<O3!s93=O3S4nQ4lQ27fM!sk%71H!si$7S4o!#@p12>O3!s93?O3S4pg01E7S4q!v?x?!#D}+!v<9Q4kQ3wQ3yO2O3pB0127f0O1!u=%!s6$6!s6+6i283H26!s=$8i293H25!s3$9f{O5i2:3H24!s7$:i2;3H2!sx%;fzO5i2<3H2!#PK$<i2=3H21!s3$=!sD%>3H20!s7$>i2?3H19!s3$?fyO5i2@3H18!s7$@i2A3H1!tj%AfxO5i2B3H1!td%Bi2C3H1!td%C!t$%D3H1!td%Di2E3H1!td%Ef|O5i2F3H1!td%Fi2G3H1!td%Gf~O5i2H3H1!td%Hi2I2H!tc%Ip+01AO5i2J2H!te%Ji2K2H!td%Kp+01CO5i2L2H!tf%Li2M2H!te%Mp+01EO5i2N2H!tg%Ni2O2H!tf%Op+01GO5i2P2H!th%Pi2Q2H!tg%Qp+01YO5i2R2H!ti%!%i\$7p+01HO5g01EQS4r!y#03qQ3sO4g01EhS4s!#U]9Ep+01_O6O3eO!%mX+p+01cQ3qO2Q1xQ3sO1S4tO3p+01]!#JB%40Q1mQ!#Tt$40!#Tt$3peS4up,1SQ!#TN7!#Ii,vQ4U!{+,3xQ42O3S4w!s:-}!s:&x!s:,42!s:&y!s:-5!s:&!#T?,4;!s:&{!s:->!s:&|!s:-A!s:&}!s:-D!s:&!#TO,4G!s:%50!s:-J!s:&1!}D>1`!}D$42!#N+-4M!s73O!s73R!s7%!#Mq'5!}~6!~&%v!#Mq5c!w-+53!#Mq2bO1O2S54Q4YQ3vQ!w8%!w&%!vt%!vf%!vX%!vJ%!v<%!v-%!ux%!ujAb!uj,!u-<54!#MO+c!#MO&55!#MO/!tjwd!tjF!#ML4!tXwf!tXG!#MI3!tXwh!tXG!#MF3!tXwj!tXG!#MC3!tXwl!tXG!#M@3!tXwn!tXG!#M=3!tXv20!tXG!#M:3!tXw2!tXG!#M73!tXw4!tXG!#M4&!#KI%!tXy6!tXF!#Lr4!tXw8!v2G!#Lo&!#JK'!tXw:!v2G!tO$4mQ4n!#Ig2>O3S56Q4oQ4p!#I@2@O3S57g01G=S58!u4x@!u4?S59O2S5:O2Q58Q4xQ5:Q4qQ4yQ59!#IX%4!sM$;O3O3!#I_D!s6$!#FW$9f|O!#F6$:!s+$;f{!s6&<!s+$=!s6+>!s+$?fz!s6&@!s+$Afy!s6&B!s+$C!sV+D!s+$Ef}!s6&F!s+$Gp+01@!s9&H!s+$Ip+01B!s9&J!s+$Kp+01D!s9&L!s+$Mp+01F!s9&N!s+$Op!#G9$!s3$P!s+$Qp+01Z!s9&!#G_,IO5Q!#GZ1!#F;$O4Q!#GV@`!#GV6dQ4uO2Q1x!si$1!#GT$^!#jp&{!#GT+1{!#GT+5<!#84%aO1!#GZ8!#CR,=Q5!#DR,3xQ4X!#Dc-3}!s7242!s735!s73;!s73>!s73A!s73D!s73G!s73J!s73X!s73M!s73O!s73R!s7%!#G#&!s$9Q5=!#F|5d!%qn'!#Fy1c!#Fy$>Q55!ve1Z!ve3Z!ve3Z!ve3Z!ve3Z!ve3Z!ve3Z!ve3Z!ve3Z!ve3!s71Z!s73M!s73O!s73R!s7%!veC>!#H[+d!#H[%!#HX/!vI,[!vI3[!vI3[!vI3[!vI3[!vI3[!vI3[!vI3[!vI3[!vI3!s71[!s73M!s73O!s73R!s7%!vIB!#J:4!v:,\!v:3\!v:3\!v:3\!v:3\!v:3\!v:3\!v:3\!v:3\!v:3!s71\!s73M!s73O!s73R!s7%!v:C!#Kt3!v:,]!v:3]!v:3]!v:3]!v:3]!v:3]!v:3]!v:3]!v:3]!v:3!s71]!s73M!s73O!s73R!s7%!v:C!#MV3!v:,^!v:3^!v:3^!v:3^!v:3^!v:3^!v:3^!v:3^!v:3^!v:3!s71^!s73M!s73O!s73R!s7%!v:C!#O83!v:,_!v:3_!v:3_!v:3_!v:3_!v:3_!v:3_!v:3_!v:3_!v:3!s71_!s73M!s73O!s73R!s7%!v:C!#Pr3!v:,`!v:3`!v:3`!v:3`!v:3`!v:3`!v:3`!v:3`!v:3`!v:3!s71`!s73M!s73O!s73R!s7%!v:C!#RT3!v:,a!v:3a!v:3a!v:3a!v:3a!v:3a!v:3a!v:3a!v:3a!v:3!s71a!s73M!s73O!s73R!s7%!v:C!#T63!v:,b!v:3b!v:3b!v:3b!v:3b!v:3b!v:3b!v:3b!v:3b!v:3!s71b!s73M!s73O!s73R!s7%!v:C!#Up3!v:,e!v:3e!v:3e!v:3e!v:3e!v:3e!v:3e!v:3e!v:3e!v:3!s71e!s73M!s73O!s73R!s7%!v:C!#WR3!v:,f!v:3f!v:3f!v:3f!v:3f!v:3f!v:3f!v:3f!v:3f!v:3!s71f!s73M!s73O!s73R!s7%!v:B!#Y44!v:,j!v:3j!v:3j!v:3j!v:3j!v:3j!v:3j!v:3j!v:3j!v:3!s71j!s73M!s73O!s73R!s7%!yNC!#Zn3!v:+!#X#4;O1O4S5?!vR2!s7142!s735!s73;!s73>!s73A!s73D!s73G!s73J!s725?!sH3M!s73O!s73R!s7%!yfC!#\h&56!#\h2!sd$oQ5!#R;22AO3S5@Q58!v~?A!v~%A!v~3!sc$B!w%1!s:$C!w+1!s:$D!w/1!s:$E!w21!s:$F!w51!s:$G!w81!s:$H!w;1!s:$I!w>1!s:$J!wA-!sv'K!wD1A!wD3A!wD3A!#v;/LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TO2S5U!#_8$5BQ5U!s/$CQ5T!s/$DQ5S!s/$EQ5R!s/$FQ5Q!s/$GQ5P!s/$HQ5O!s/$IQ5N!s/$JQ5MQ4qQ5KQ5L!#`$%5AO2!#_}$!s$3!#]5$!#`5I}!#`51|!#`51|!#`51{!#`51z!#`51|!#`51~!#`54A!#`54C!#`54E!#`54G!#`54I!#`54[!#`54J!#`54!#^t-!#`;Ca!#`;6eQ5<!$$k$!so,1O3g01GWS5Vg01H8S5Wg01I@S5X!$WC%cg01JFS5Yp+01fg01KJS5Z!}1$ZQ1Jp,1S!s0%Q3s!s9'!t_%!s=&!$Rj+!s\%!tJ$bO1Q1dQ1JO1!xv,g01KgS5[!s0$LnS5\g01N1S5]O4S5^O3S5_g01O5Q23g01P=g01PoS5`Q!%sy9!s%aBO1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}g01R7S5~Q1k!$:C&1!'%>%O1O1S60O1S61O4S62Q1ZQ!x;$S?Q5`Q!sw$63Q3^Q3Bg01TGS64g01UOQ64!sG$xO1S65Q5~Q3DO1O2Q1lO2!s5$GO1O2S66O4S67Q1dQ5WO1O3S68!z}$!&s9'g01VWS69Q5^Q5}O2Q!s1%61!~W$1eQ!yk,!s>$2O4eQ5VQ5WQ5_Q!t%,g01W[!sP+2HQ3sQ3^O2S6:Q3BQ3aQ3afHg01XiS6;!z9$a!yq$I!s2%f0!#3Z%1Q4k!s9%O2g01YGS6<Q3a!$Rs%2SQ3DQ2n!xX%6=O2O2S6>!sQ%gQ3aQ6>g01ZJQ3`Q3DO2!&ur+3DQ2FO3S6?O1!s9'`Q2H!sz&3C!sY'S6@O2Q6<!s6,A!$98$!$_9%Zk!t'+2PQ2F!sK&BQ!&%Q'6A!sB%6A!sB$O2!sb+[R!sb/!ta%!&M}$!s4$!s_%<Q6A!s?$!s_-\9!s_+6?!u5&6@!uH$!sJ,_!sJ6AQ3`!#h7'6@!s:&1JQ1mQ1~!s/$!s%%Zg01]ES6Cg01^1S6Dg01^]S6E!y<%_FS6F!vS$?O2Q!s<+!&R=%`X!s-%a9!&#X$2Q!sS&=O2S6GO3!sX%!s<':Q3;!z_%Hg01aW!sc%b!tl$!u6%!sN%;O2S6IO3S6J!#3u'biS6KO!|:$6CQ6D!t$1>!tk'Q6G!s@1<O2S6LQ!sp'Q!sk%dQ6C!#4~$g01cUS6M!s7$g01d5S6N!sf$!s+,g01dSS6OQ1JO1f3!s;+e1S6PQ1Jf3O2f3Q!sG&O4O4!s4/f1!sr'!sR$!zy$Q!sU1g01eOS6R!'04%1emS6Sg01fQS6T!s;'g<S6Ug01g[S6VQ6Vg01h;S6WQ6SQ!sL&Q6UQ!sB$Q6Wg01h[S6X!sB:i?S6Y!u=%ijS6!#8N$FO2S6[g01jMS6\Q!s<%!{N%]!tt$k4S6^O7g01kTS6_Q6V!ti$l6S6`!t77Q!tN9Q!tI$Q!t9$lZS6ag01mAS6b!t>$TO2S6cO4Q6^O7!shBcQ6\Q6]!sS&O7O8Q!te&!v5:!vL=mdS6d!u;V]g01nHS6eQ6[!tV'6!tT,!sb>g01noS6f!sm$!ur$14O2S6gQ6]O3Q6eQ!sB$g01oR!t9%!sM'3O2S6hO3Q6cO3!tC'!uqE!wjXQ6aQ6g!wUI!uA%g!yP&2LO2S6iO3Q6ag0205S6j!sG$!#?E$vO2S6kQ10!&14$3S6l!x6+!uA,!u&]!t[%h!{,'GO2O3S6m!u@Im!yo$!t}%kQ1;O3S6n!y}-O8O8g020!sk-WO2S6og021:f0f2Q4lQ!'-`%21lf0f2O2Q23O3dg022X!v?$Ff1O3O4S6pi2S4__ffpB212Si2T8__varmap!s8$Ti2U5__wit!s5$Ui2V4__x!$Gh$Vi2W4__x!$H&$Wi2X4__x!#<G$!t6$!s%%!#:J,f!yW$qQ2Pf3!#:K/Q6?Q4S!s2&!#9B$2H!sJ&!#;|'f2O2f4!#;d+Q1GQ6q!&dC$f3!xe$Q2CO2!#;&%<Q2F!sl&GO2S6r!#;m%r!&:j,:!#8f$s!tX,!s+212V!s+$W!s+$Xf0f2p,1Sf3f7f8p+01KO6i2Y7__arith!vD$Yi2Z;liafast_de!vh%Zi2[1r!s1$[i2\1q!s1$\!s+$O!s+$P!s+$Q!s+$R!#LV$O3O6O8Q1NQ6MQ1?O1S6tQ6t!${6&>Q6tO1g0237!#AC%dQ1xQ2HQ69Q!#H^$gQ!#HYdc!#HY6Q5[O3Q5\Q5]O4S6uQ63O2Q3^O2O1Q3BO4g0247S6vQ6tf0!$|y$!#D1$24Yf0O1Q69Q6uQ66O2O3O2i2]2bs!yR$]O2!#D837O4eg025VS6w!#D=$O2O6O6g0267S6x!sS/1ZQ5WQ62Q68!{L%yeQ6yg027>!sa$!t$'dQ6uO3!sU'7!s^,!#F?'O3S6zf0O4Q!t0+d!u'$zO4S6{eQ6{g028LS6|!#M_/hQ1|O2S6}!#Mb+d!#Mb$!%$9,!sP&4!z@$~!$/I,S70!sM51wO2S71Q4tO3S72Q1~O2S73O2f2Q6|Q70Q73f3!s1$2Q1~f4Q1mO4O4!%&R%!sr$!t^%!y2+h!y2fd!y2E74Q5}O2!ut1!ug$Q69Q74Q65!sD371!sD-3!sD'!%&/%S75eQ75eg028gQ74!v>&ZQ1[!yv%9oS76O2S77Q!'HR$76Q1{Q5}O4Q1ZQ!s=/40Q65!s=51vQ63O4Q1dQ77!uP'S78O3S79eQ79Q6!&f%$GQ2Pp!&w`6!s%~!s%Q!$b`HS7:!sKE!s$AS7;O1S7<O2S7=O!''O'!$i1$sO2S7>Q2PQ3sQ!sJ%?O2S7@!sM'~!vg$!z-'k!&F6$7AO2S7BO2S7C!sO'eQ2P!zI,!sq%DO2S7E!t@0!z\%eO1O2S7F!$1?+e!%&Q$7:O1S7GO2S7HO2S7I!|^&JO2S7KO2S7LO!|f$2GQ7=g02;7S7M!tF,3F!#sT%!uU%FO2S7N!s4'C!sN1!#9P0Q7M!&yq+!sm%`Q!sb0_!sb<g02;h!&KU&!#Ou%1v!#O'$2F!s</3F!tD2!sH&vO2S7OQ1~g02<P!sq%f1O3pB0000i2^2HapB012^Q!sM$Q7N!#;Q,^Q7MQ1^Q2i!{V$3!v|%P!u=&!t0$7PO2!uE0!sE&!u{4!$]f$!s_$G!sW/!s>+!vU51^Q2a!tH/Q!tH0Q!tH3Q!sn>M!sn/R!sn0R!sn3R!sn71mi2_6__sat0pB212_i2`!s6%!#bs$`i2a!s6%2!s6$ai2b!s6%3!s6$bi2c!s6%4!s6$ci2d!s6%5!s6$di2e!s6%6!s6$ei2f!s6%!$j}$fS7SQ1~p-0Q1J!#Pi&Q!#P`%!#O[%!uT$TQ!#OH%!#Hnuh!#Eq%S7Ug02=4S7V!s[7f3O6S7WO7S7X!#H1'7UO8Q6oQ6!#AW$S!s+$T!s+$U!#E6&g4__p!#ED$gS7Y!uc'!#D}&0O2!uZ%Z!s7&1!wl-!#CA&gS7[f0Q2Np,1Sp+01GO!wH%Y!s+$ZQ!vf?!v\\7W!#KzGhQ!#Ko%Q!#KL7!sh@hQ!#S3'!#5^$\!wT+]!vyC!vq%!vn+f1!v_$Hf0!#Gm/2Pf!#6b&^!vv5f0Q2G!vs:O4Q6|Q7@Q7L!s/$>Q7?!w/1JQ!#YJ2L!s/'HQ6I!#Y+5S7_!{F,!#X%$!#Xj%1Q6QO4S7`!{Qx!w$$4hO2!#P^$=XS7a!wG'!#Rv$1!#3Q'b!#Rv'Q!{q:4O6S7cO7S7d!#S?C!teE3rO2S7eQ6\Q7b!xm+f!yXJ!}{$!uC+7eO3S7!#Sy&O8!yZHW!y`1!}S'4hQ1^f0f1O2O2f2O2S7hQ2PQ3r!s3%i!#:0&^f2!u;&j!#NA3!#N;0gf0Q33!%H4$2spfifkO5!~#~!~#Kh!}t2S7k!wEI7g!w}$\!#Y?,!}iSf0!}a&S7lQ2PQ1^f1!vm&m!}o$!}l9=!$O='K!}m8CQ7KQ6|Q2~Q7B!vu%Q7YQ7[f0Q31!#C-&fj!#6G~!#6GK!wF%!{t%0O2!#6D^A!se,!wSY!tO$!#66&A!wE;~!v`;!wE&EQ7J!wE$eQ7D!wE22j!#E4'fr!#:g~!#:gT!#P4$hO2!#:o<!#:7_h!#:7+!#:,:e!v;<!vy&IQ1~!s/$FQ7H!vOb!#@Z,!vq;!#fWVhQ6e!vk&6!{6-6S7n!#Ar/!vhP7Z!#Yu$f1Q60O3!#_S'S7o!#Aq%2!#6};!vx$!#MW&g!$Wp&!s5+p+01_p+01`O4!zM~!zMKh!#dp00!%K^$3!~u6!xD:n!#3?UG!#3?,!{HVPf0!vs$O2Q7oQ2Pf2!sy$!wV?<!#RD+g!#|{$!wVCO!#[Y+!#[]'!'H|'2>;S7p!#[_%i!#[_ee!#[_EqQ5xO2S7!#ep%7rQ7<!#f=&!#Tx'7pQ7qQ5yO2S7s!sO&s!sO>zO2S7t!sO&t!#7z$!sO8{O2S7u!sO&u!sx>|O2S7v!sO&v!x[%2!%`-/S7weQ7weg02??Q7q!#\|$g02@HS7xQ1JO2S7yQ1]Q!s4$Q5xQ7<O4S7zQ1ZQ!s@0y!s@&{!s@4zQ7AO4S7|!s@4{!sZ&}!s@4|Q7GO4S7~Q1dQ7yO1S80!wU,S81O2S82eQ82!#}8$eQ1~eg02@g!xy&j!xyff!xyDQ80O2S83eQ83Q6|g02B0!#eF%h!tW&k!tWfg!zRE84Q1]g02C8S85!#pS$D>Q!$/=%bO3S86g02EDS87O4S88O4S89!#9J%!yK%6:!#VI%!$,l$bO2Q6sO2!#Lk2!#L:,!#K}D!#JID!#IiP!#=J$7!#v/&3^O2O3S8:!#Iqa7hQ!#IO'2HQ7j!t$%!#IMPkfm!#IMo!#H\J!v23b!#@V'n!#DBV7l!xs&7m!xs,!#H\BM!#@B3!#tw,Q69Q8!#j-$S8;!vy&!t3&8;!t3,O2eg02EdS8<Q84Q86O2eQ21!tf$TQ!{<$Q88O3g02Fi!|t+84Q1g!sD-S8=O4Q!si&=O2n010!s#$20101eQ89eQ1mO4g02Gm!sl0ZQ1[!so%O2S8>Q88Q1dQ8>O1O3S8?O4S8@eQ8@Q5VQ1[Q1[Q76!#5y$8AQ7xO2S8BQ8B!sl$AQ7xp-0f0!sM+p-0f1g02I6S8C!%sh&]Q1<Q7x!#uS121!#3:em!#3:Cf1O2f0O2O1f2O4O2i2h1yi2i1si2j1kn200112h00012112i12ji2k1ai2l1n!sD&k!sD'h12l!y^$kS8DQ1]!uy%Q1]!ut%!#48$O4Q3BO4S8E!vx$BO1S8Fg02J;!v/&32p,1KQ!$:l$6=p,3FRf!$:I%6=O!#8;%!#ak4!#YE$!|`,!#V~D!#dt'!|8$!$/7&!|6;Q!%S_%3O1Q3DO2f!#di$Yi2m7!#{w%!s7$m!#[q3!tx3!#[E$Qf!u'+O4!#E#Zc!#TTAe!uQ$!#[/$!+7[%2S8G!#E#5!#\KU!#Ys'8GO3S8HQ6aQ!#7-'!#4_F8:!$1+%!#7|&8H!sr$!tm+!#ZdZf2Q2<Q3r!#Za$!#47%1^f1f2O2S8I!#52&^O2S8J!#48+J!$';'8If!#AV%!#8I=4c!#8I+o!#F/1:Q!~AC1l!~Afh!#>UEK!$$n3O2S8LeQ!s&'6wQ8BQ8DO2O6g02KFS8M!u2&8KQ1Z!sD$EQ8FO3S8NO3S8OeQ8OQ4kQ6M!}z&PQ8NO2Q1IQ8Pg02LLS8QQ1Pg02MSQ80!ts$[Q76Q76!tU$1ZQ76Q!$Kd%!'@E$8RQ1dQ76!#{x$!}Y+!#x_'1!s21!s%73{!#x/98S!s3,!t&41!s/7!t<-3P!s|9!s$%S8T!sx:1!u,4!t%'!sxA!x@1Q1dg02NVO1O5S8UQ3@Q2!v>$21!s/$dQ21!#:>$V!tV$>!va$Q6vQ76Q66!#hT$!s<&!sN%Wg02O[S8X!#~92!vD/S8YQ78Q81Q2o!zdci!zd7O2Q8?O5O7Q!yj%ZdQ8Zg02Pgp,2fxQ1PQ!ud%8VQ8W!tZ&8?p+01n!t\`j!t\7S8[Q5[!|C%Q8Y!&1c-kQ1Sg02R2Q5~Q8TO1S8\!z~-;!{4+8R!s/&63!sF-=!{T0>!s40?!s40@!s40A!s40B!s4/5a!s4+66!s=-c!s=,!sT/e!sb0f!s40g!s40h!s40i!s40j!s40k!s40l!s40m!s40n!s40o!s40p!s40q!s40r!uC,5!s=-t!sK0u!s40v!s40wO1!#3W+!s$aS8]!}=%S;S8^O1Q3:Q5|!t<&yQ!#Rj'!#RY'!#RH'!#R7'7~!s/&!#R@'3;!}6&7!#5V%_!$1D%!sJ/!#5t$Q!sB8<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=85a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=%!#ZP-!s$cQ1ZQ85Q86Q1dQ85!#>d$d!#No%85!#?<$!s@%Q1!#O/$BQ76O2S8`Q1]!s4%Q8EQ66O4!sP$`!~w$9S8aQ6z!#A#%4k!#^<$TAS8bQ6M!$AD$2S8c!sj$!s9+Q!s[$O4S8d!#A,%cg02UJ!#:U+23!#:X%8XQ!#<:18[!#;C%S8eQ!$BP&8Q8dO3dQ4lg02VKS8fQ16f0O1Q16f1O!+Uu$IQ16f2O1f1!&DX$!$E,%ViS8gf3f2O2Q!s/$1!#Xd$h!#F<$!$Ju%8gf2f1!sI%2!$Eo,6f3O1!sA$!%J8&8iQ8h!sB&4O1!t$$!$^='2WS!+fG%3f0n20!#Sd&!+Xq$000i2n2b!$M0$ni2o2b!$/+$o!s+$lS8jQ!uR48ipB112n!s+$o!s+$lS8kf0Q1;!#<z&Q1xQ8YO1S8l!#Ov%8Y!wB%!uR$!sP-!uY$Q1;Q8lO2O3d!#Hj%7f6f5f4f3f2Q6;Q8PQ8N!s+$!#Fl&!#Hf$o!#HfekO!#HfDmf0O3i2p1!#S<$pf1Q8Q!yV7eO7f0O6ON!&K@,Gg02X7S8nQ8mg02Y<Q8aO1S8o!&J`&3pQ!$Ri&Z@S8pf0g02[Gg02\OQ78g02]WO2Q8oO!yK$7O3S8q!$HG'!y?%S8!&J2%21!yh%!#L{,[!tR%^ZS8s!#Y:%lQ8mQ8aO4!&Lr:o!#B5-l!&Lr$!'@7&0!$Fu%!uE$_^!uE&t!+6z$2``S8uQ8m!s_$g02ag!sG&vO3!sn$O4!#Nm&!&J7$!vI/Q8n!#YL%0!xIfl!xIFwQ!wO0!vw+!vn+2!vn8Q!vi+mQ8w!vi?20!vi/m!vi:wQ!v_%Q8uQ8w!s~&!vP9!&R3W23!tT-20!s}$S8x!&R6/!+l-$!+l~%Q3sQ3rO4S8yQ!+lg,8z!yz%!&R[,!s]$8yQ1eO3S8{!&Ri&!sK$!&RiQ3r!&Ri&o!&Ri623!&Ri;23!&Riw22!&RiFo!&RiT!{T22!{Tfn!{TF|!{TC4!{TBoQ8|!{T@2!{T/o!{T:|!{T/|!s~&!{T3!v?03!v?fo!v?F}Q8of1!v?51i!#=A$!vE&5!vEA20Q8}!vE58x!v%+!$V9&8}!v%/}!sb&!v%1!~OY7!~O/4!~O&~!~O/!~&%5!~&-!}t-5!}t^23!}t87!}t=7!}ty6!}tF23!}tU!zU+5!zUe21!zUDQ8of3!zR86!zR-8!zRB3!u&&6!u&f2!|YE90!#3-?6!z]/3!#3-04!|'&90!|'-90!sP%!|'4!v347!v3-9!v3B4!v3&7!v3f3!v3F1!~t6~!uo+5!uo'1!uo/!}x&!uo0!~rY;!w;/8!~r%92!~r59!~r99!~r_7!~r8;!~r=;!~ry:!~rG7!&iSU!zC19!zC-;!zCB7!zC&:!zCf6!zCF3!}P@:!y;/7!}P18!z_'3!z_/3!sP%!z_2!uW-8!uW&;!uWf7!uWF4!uW592!u;+9!u;'4!u;/4!tw%!u;-!|rY?!v]/<!|r&5!|r5=!|r9=!|r_;!|r8?!|r=?!|ry>!|rG;!#<fU!yg':!yg&=!ygf9!#<nE!|=>>!x^/;!|=1<!$tx-2>!t{f:!{dF6!{=/6!te%!{=0!{}/!t{,=Q1x!#pC$97!zz,O4S98f!&JX$0!sa@!u^+?!u^f;!u^F9Q8\!u^+9!u%&dQ8^!#bO$!uc5!w|-@!w|/!,3V1>Q!uw%!s=%O4!#7^$ef0O1Q98Q8jQ!#^,'jQ1;Q8T!&oT$9:Q97!#^-&T!#^-19:!#^%'97!#^%/!}J'!sr,Q3o!s2%!&+[$97O3Q6;Q1<Q97!sQ$!uJ9B!uJ/?!#4$%;!uM+@f0!s?,O4i2q1b!xE$qf1Q9:f0O6!t$;A!t$/>!vL1?Q9:!s=,O4g02bjS9<!#69UE!t5/B!t5%!#663C!#668C!#66^A!#667E!#66<E!#66xD!#66FA!#66Of@Q9<!wIMD!wI/A!xX1!yv%!,<V+!w_2B!w_9B!w__!,4^0ifB!wY$!wK&!,4h5!sH$q!sH/!wmwC!wmG@fB!wmFp!}H$!wh,!w_<!'tW-2@!w_1A!w_'!sB,!wb2A!wb9A!wbY!t5$!u0$!we2A!we/!'t}$S9=!wh2A!wh/!'u/$S9>!wkn!tm+B!wnG?fA!wn>!vp%6|!#;@0!#6S,!wA/?!wA7!tX$@O3S9?!wG5!sC&4S9@!wMS!wK,p+02>O<S9A!w-,2:!w#&!|@%S9BO3S9C!sG-;!sG,!wH$DO3S9E!wKp!th$AO?S9F!wNE>f@O7S9G!%-b$9HO2S9IO2S9JO2S9KO2S9LO2S9MO2f0Q6|Q9?Q9Mg02cDS9N!w3'!%/6$9@Q9Lg02dP!w35Q9NQ8{!sS&O5!sU$AQ9Kp+02=!s4$CQ9J!#<^&B!zs$IQ1<f0Q9=O!%C~$qQ4k!sE%O2Q2:f8Q1nQ!&mB$8pQ!$4c$3pQ1|!s/'!'/A'6O!'/A$Q1dQ3p!#@k$S9O!z3&6!tN$EQ9I!tN'D!tN0>!tN3DO2Q2;f8Q1q!tN-qQ!sx2FQ9H!{'$!,IYA!w{$!,I\/!x5-3S9PQ1!,@o;!sb%5S9Q!se$!y~$21Q22!|,$!,PJ$9R!%oS2@!#zg'9S!sX'6!sX/TQ57!sH'UO2S9V!z22!zI%!z8'!tT+WO2S9XO2S9YO2p+023!v$$PQ9!#y0%6|Q9QQ9Xp+01k!s4$VQ9W!s/$SQ9UQ9Rg02ek!&G}42!,DD'S9ZQ27Q5@!s5'[p!%@{$lO4i2r2_!%jH$rQ9Tg02fFQ9ZQ!sJ/!sD%O4p+01f!$cx'6|Q!{l$!&Jv&!%iv/f!#pd$!%im;!#5S$O6!%r]/!%s-+f2f1O4S9!&?U29!&?U2!s725!s73;!s73>!s73A!s73D!s73G!s73J!s72!%u4-3aO4S9]!sY3M!s73O!s73R!s7%!%w6>Q!#::'Df3O2Q1xf2O1O3f0!v`63f2O4S9^O3g02faS9_!ty$J!s+$!'CW%Q1Jf0f0i2s1p!$SB%s!$&U$12q121i2t1e!xl$tS9`!t,04f3O4S9a!#H]$!,\0$_f3O3Q!t7%3p!t703pf0f1!t27!t,'b!t,05f4O4S9cf1!t,%3pQ1wf5O3!s3,6!uP$g>S9d!s8%!s+$!tX'7O!,`{,J!#]{$x!,dw$!#]v&012[!sW,6O3Q9d!s3%!s+$!sc+Q1wO!,aB+i2u1v!sc$u!#5S%!#:>$K!sM&!#5]+1y!#5]&p!#Cj$w!t%$mQ1~Q4q!wy,3x!{L2!s7142!s735!s73;!s73>!s73A!s73D!s73G!s73J!s72!%}Z4HO1O4!s]3M!s73O!s73R!s7%!{P@!&}V%xO2O3i2v2X!$X&$v!#3m%3x!%vP@2G!%vP'ifI!w`$fAQ1w!#9s,w!#9s,f7f0O!%zV$7!s20!%{&'!s0,i2w3Hin!sG$wf0O!&03-}Q9!&FV2!s725!s73;!s73>!s73A!s73D!s73G!s73J!s729]!sH3M!s73O!s73R!s7%!wl@!up0!&?d2!s725!s73;!s73>!s73A!s73D!s73G!s73J!s729]!sH3M!s73O!s73R!s7%!up=Q!~z+Ff5!~y%4!#7-0}Q9c!#5a'1JQ9`Q3}!#54+6f5O4S9e!#6;,3Gf5!#6;-9b!sX07f6O4S9f!#5f,3|!#5;&!s3%8!#4o$!s3$!#5a+3Gf9!#5a-L!#5a&:!#5a93G!sp'!s3$!#5a/LQ3!,o}-!#5\5M!sH&!#5\,x!%z0$!#5a,F!tp$G!#5a%!&2F-3}!wP/3}!s7$S9g!yo0!sK145!s73;!s73>!s73A!s73D!s73G!s73J!s72!#5d4J!#5d$!s]1M!s73O!s73R!s7%!z+=S9hO2Q4qQ9gQ9h!#5p&}O2O3O3!#5l0}!#5lAI!#5l,K!wp$fCQ3|!#5l+3|!#5l-9!#5`,9!#5l@!#5e642!{l%!wq/!s72;!s73>!s73A!s73D!s73G!s73J!s729]!sH3M!s73O!s73R!s7%!~b>!u]0!&GW2!s72;!s73>!s73A!s73D!s73G!s73J!s729]!sH3M!s73O!s73R!s7%!u];Q!~X+Hf7!~W%6!#5?/42Q9f!#5?142!#4e+8f7O4S9i!#5?+p,1Sf7!#5@1!sY/9f8O4S9j!#5@,41!#4r&!s3%:!#5@'41!#5@'!t#$;!#5A-N!#5A&<!#5A8!sX$!sr&!#lo&!#5C,NQ41!#5C@O!sH&!#5C-p!&p$&!#5D'HQ!'b{$!#5E+!&vGvL!&vG?9kO2S9l!&vG'9l!&vG%9kQ!&v<+!#3Q,42!#3QAK!#3Q,M!u~$fEQ41!#3Q+41!#3Q-;!#3E,;!#3QU5!y~%!|a0!&M~2!s72A!s73D!s73G!s73J!s729]!sH3M!s73O!s73R!s7%!|a<!uJ0i!uJ3i!uJ3i!uJ3i!uJ3i!uJ3i!uJ3i!uJ3i!uJ3i!uJ3i!uJ3i!uJ<Q!#M@+f9!#M},!#3'+5Q9j!#3'25!~P,:f9O4S9m!#AD,!#vj&!~V$!#30/!s^-;f:O4S9n!#30-4!~a'!s3%<!#30+4!#AJ+!t++=!#35-P!#35&>!#AP9!s]+<!#AV'!#xb+!#3?,PQ44!#3?@Q!sH&!#A\/!sr'!#3D0JQ!'n`,!#Ah545!wp/3}!s7$S9o!x+-2!s:&p!z:0!s:%q!z=0!ss14>!s73A!s73D!s73G!s73J!s72!#4h4N!#4h$!s]1M!s73O!s73R!s7%!zR9S9rO2S9sO2S9t!#5L$9oQ9t!s/$pQ9sQ4qQ9qQ9r!#B-%45O!&Kt'!#5_05!#5_AM!#5_,O!xF$fGQ44!#5_,4!#5_-=!#5S,=!#5_U;!|Z%!wk/!s72A!s73D!s73G!s73J!s729]!sH3M!s73O!s73R!s7%!#3&9!u70m!u73m!u73m!u73m!u73m!u73m!u73m!u73m!u73m!u73m!u7:Q!#Lp+f;!#MU,!#59+;Q9n!#592;!#4Y+<f;O4S9u!#59,4:f;!#532!sX-=f<O4S9v!#53-7!#4_&!s3%>!#53+7!#53+4:!-2}$!u$'R!#5,&@!#5,94:!sp'!s3$!#4y/RQ47!#4y@S!sH&!#4y/4:!#4s0LQ47!t%$!#4m4;!wJ/3}!s7$S9!'RB,42!s:&!'RB-5!s:&!'RB-;!s:&!'RB->!t/24A!s73D!s73G!s73J!s72!#4p4P!#4p$!s]1M!s73O!s73R!s7%!z/7S9{O2S9|O2S9}O2S9~!#4s%wQ9!v_$9xQ9}!s/$yQ9|Q4qQ9zQ9{!#4|&;!#4|+!#4~2;!#4~AO!#4~,Q!xK$fI!x,$!#4~'7!#4~-?!#4r,?!#4~U>!|G%!wh/!s72D!s73G!s73J!s729]!sH3M!s73O!s73R!s7%!~\8!t|0u!t|3u!t|3u!t|3u!t|3u!t|3u!t|3u!t|3u!t|3u!t|8Q!#L,+f=!#Ll,!#4X+>Q9v!#4X2>!#3~+>f=O4S:0!#]1-jf=!#4X2!sX-?f>O4S:1!#4X-!-@1%!s3'@!#4X+=!#4X+3j!-:h$!u$'T!#4X&B!#]1:j!sp'!s3$!#4X/TQ4=!#4X@U!sH&!#]10j!#4X0N!tp$j!#4X6>!wH/3}!s7$S:!#U_0!s:%!wp/5!s:&4!s:-;!s:&5!yp0!s:%6!ys0!tC14D!s73G!s73J!s72!#4[4R!#4[$!s]1M!s73O!s73R!s7%!z05S:7O2S:8O2S:9O2S::O2S:;!#4^$:2Q:;!s/$3Q::!s/$4Q:9!s/$5Q:8Q4qQ:6Q:7!#4g&>!#4g-!#4i2>!#4iAQ!#4i,S!x\$fKQ4=!#4i,=!#4i-A!#4],A!#4iUA!|X%!we/!s72G!s73J!s729]!sH3M!s73O!s73R!s7%!~Z6!ti/:0!ti2!s72G!s73J!s729]!sH3M!s73O!s73R!s7%!ti3Q!#M1+f?!#Mz,!#4C+AQ:1!#4C2A!#3i+@f?O4S:<!#Au-9f?!#4C2!sX-Af@O4S:=!#4C-@!#3u&!s3%B!#4C+@!#Au,9fC!#4C-V!#4C&D!#Au:9!sp'!s3$!#4C/VQ4@!#4C@W!sH&!#Au09!#4C0PQ4@!t%$!#4C4!&uV24AO3S:>!wZ-2!s:&!+>9,45!s:&@!s:-;!s:&A!s:->!s:&!&vN-A!s:&!&vN-D!tW24G!s73J!s72!#4F4T!#4F$!s]1M!s73O!s73R!s7%!z13S:DO2S:EO2S:FO2S:GO2S:HO2S:I!#4I%>Q:I!s/$?Q:H!s/$@Q:G!s/$AQ:F!s/$BQ:EQ4qQ:CQ:D!#4R&!&u/3!#4T0A!#4TAS!#4T,U!xm$fM!xO$!#4T'@!#4T-C!#4H,C!#4TUD!|i%!wb/!s72J!s729]!sH3M!s73O!s73R!s7%!~X4!tV0<!tV3<!tV3<!tV3<!tV3<!tV3<!tV3<!tV4Q!#L>+fA!#L{,!#4-+DQ:=!#4-2D!#3T+BfAO4S:J!#AK-efA!#4-2!sX-CfBO4S:K!#4--C!#3`&!s3%D!#4-+C!#AK,efE!#4--X!#4-&F!#AK:e!sp'!s3$!#4-/XQ4C!#4-@Y!sH&!#AK0e!#4-0R!tp$e!#4-6D!wD/3}!s7$S:L!wX-2!s:&M!s:-5!s:&!'P',4;!s:&O!s:->!s:&P!s:-A!s:&Q!yr0!s:%R!yu0!tk14J!s72!#414V!#41$!s]1M!s73O!s73R!s7%!z21S:SO2S:TO2S:UO2S:VO2S:WO2S:XO2S:Y!#44%LQ:Y!s/$MQ:X!s/$NQ:W!s/$OQ:V!s/$PQ:U!s/$QQ:TQ4qQ:RQ:S!#4=&D!#4=2!#4?2D!#4?AU!#4?,W!x~$fOQ4C!#4?,C!#4?-E!#43,E!#4?UG!|z%!w_/!s719]!sH3M!s73O!s73R!s7%!~V2!tC0J!tC3J!tC3J!tC3J!tC3J!tC3J!tC2Q!#KW+fC!#L<,!#3q+GQ:K!#3q2G!#3?+DfCO4S:Z!#3q-ffC!#3q2!sX-EfDO4S:[!#3q-F!#3K&!s3%F!#3q+F!#3q,ffG!#3q-Z!#3q&H!#3q:f!sp'!s3$!#3q/ZQ4F!#3q@[!sH&!#3q0f!#3q0T!tp$f!#3q6G!#3q2GO3S:\!wV-2!s:&!'R~,45!s:&^!s:-;!s:&_!s:->!s:&`!s:-A!s:&a!s:-D!s:&b!ys0!s:%c!yv0!u#1!#3t4X!#3t$G!#3t2G!#3t2G!#3t2G!z32S:dO2S:eO2S:fO2S:gO2S:hO2S:iO2S:jO2S:k!#3w%\Q:k!s/$]Q:j!s/$^Q:i!s/$_Q:h!s/$`Q:g!s/$aQ:f!s/$bQ:eQ4qQ:cQ:d!#4$&G!#4$4!#4&2G!#4&AW!#4&,Y!y7$fQQ4F!#4&,F!#4&-G!#3v,G!#4&UJ!}3%!s7+9]!s724M!s73O!s73R!s7%!~T0!t00Z!t03!'h`2!s72O!s73R!s7%!t0,Q!#Jp+fE!#KU,!#3\+JQ:[!#3\2J!#3&+FfEO4S:l!#3\-[fE!#3\2!sX-GfFO4S:m!#3\-I!#36&!s3%H!#3\+I!#3\,[fI!#3\-\!#3\&J!#3\:[!sp'!s3$!#3\/\Q4I!#3\@]!sH&!#3\0[!#3\0V!tp$[!#3\6J!#3\2JO3S:n!wT-2!s:&!#vQ-5!s:&!#vQ-;!s:&!#vQ->!s:&r!s:-A!s:&s!s:-D!s:&t!s:-G!s:&u!yt0!s:%v!s:,!#3_4Z!#3_$!#:l2!s72O!s73R!s7%!z4,S:wO2S:xO2S:yO2S:zO2S:{O2S:|O2S:}O2S:~O2S;0!#3b%nQ;0!s/$oQ:!w-$:pQ:}!s/$qQ:|!s/$rQ:{!s/$sQ:z!s/$tQ:y!s/$uQ:xQ4qQ:vQ:w!#3k&J!#3k6!#3m2J!#3mAY!#3m,[!yH$fSQ4I!#3m,I!#3m-I!#3a,I!#3mT9]!}D%!wD/!s72O!s73R!s7%!~R-!su0l!su3l!su3l!su3l!su-Q!#J1+fG!#Jn,!#3G'9]Q:m!#3G19]!~m,HfGO4S;1!#3G-a!~m$!#3G-!sX/IfHO4S;2!$T0-|!~y'!s3%J!#3G'1!$EH-afK!#3G-^!#3G&L!#3G:a!sp'1!'=q-!sc%!&wb$;3!#3J1g02gZ!sJ&]!sJ&4!$}t/_!$}te[!$}tCg02h8Q8!tQ%!%a#$xQ3aO1S;5fYQ1|O!'?{$<Q;5O2S;6!wE&<Q;4Q;5!${w';5!#5Y-;5!#5T&Q;6Q;3f0O6i2x2Ax!zs$xfK!{;-K!#<6UM!yD%!z?0!#|<2:!#|<-!sb0;!#VK2!s72R!s7%!sb%!x:,ZfI!#Ev,!#;B+MQ;2!#;B2M!zG,JfIO4S;7!zy,!x%'!zL$!#;G/!s]-KfJO4S;8!#;G-L!zX'!s3%L!#;G+L!z~+!t'+M!{'/`!{''N!{'9!s\+!sz&!yv/!{5-`Q4L!#;V@a!sH&!$?:0!sq%!#;[0ZQ!+u<+!#;`6M!#;`2MO3S;9!wn-2!s:&:!s:-5!s:&;!s:-;!s:&!+zT,4>!s:&=!s:-A!s:&!#cE-D!s:&!#cE-G!s:&!#cE-J!s:&!#cE,!#;`4^!#;`$!sO$!#cZ-M!s:&!#cZ-O!ux24R!s7%!zT%S;DO2S;EO2S;FO2S;GO2S;HO2S;IO2S;JO2S;KO2S;LO2S;MO2S;N!#;l$;9Q;N!s/$:Q;M!s/$;Q;L!s/$<Q;K!s/$=Q;J!s/$>Q;I!s/$?Q;H!s/$@Q;G!s/$AQ;F!s/$BQ;EQ4qQ;CQ;!#c+'M!#;~8!#<&4M!#<&A]!#<&,_!yt$fWQ4L!#<&,L!#<&-M!#3U,M!#3aUO!~+%!~l02!~l,!sO07!sO37!sO&Q!|@+\fK!#EU,!#3;+OQ;8!#3;2O!~\,LfKO4S;O!#;6-QfK!#362!sX-MfLO4S;P!#36-N!~c'!s3%N!#36+N!#;6,QfO!#31-b!#31&P!#;6:Q!sp'!s3$!#3#/bQ4N!#3#@c!sH&!#GW0Q!~z1\!tp$Q!~u7O!~u3OO3S;!#_t-2!s:&!#_t-5!s:&S!s:-;!s:&T!s:->!s:&!+/A,4A!s:&V!s:-D!s:&W!s:-G!s:&X!s:-J!s:&!++},!~u5!+\/%!sO$Z!sc-M!s:&[!z40!s:%!#Vv-R!v4%4SO2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2S;eO2S;fO2S;gO2S;h!~{&QQ;h!s/$RQ;g!s/$SQ;f!s/$TQ;e!s/$UQ;d!s/$VQ;c!s/$WQ;b!s/$XQ;a!s/$YQ;`!s/$ZQ;_!s/$[Q;^Q4qQ;\Q;]!#3+&O!#3+<!#3-2O!#3-A!+ch+ifa!y{$fYQ4N!#3-,N!#3--O!~z-O!#3-UR!}w%!~L$!s<0!wQ%Q!{y+^fM!#Dn,!~`,RQ;P!~`3R!~-,NfMO4!~]-4Q!~'$!~]0!sU-OfNO4!~Z/P!~4'!s3%P!~Z,P!~Z,4QfQ!~Z/d!~Z'R!~Z:4Q!sp'!s3$!~Z0dQ4P!~ZAe!sH&!#yd0!~Z2^Q4P!t%$!~Z5R!~Z3RO3S;i!~Z1!s:$j!~Z1!s:$k!~Z1!s:$l!~Z1!s:$m!~Z1!s:$n!~Z1!s:$o!~Z1!s:$p!~Z1!s:$q!~Z?!+dw%!sO$r!~Z1!s:$s!~Z1!s:$t!~Z1!s:$u!~]&vO2S;wO2S;xO2S;yO2S;zO2S;{O2S;|O2S;}O2S;~O2S<0O2S<1O2S<2!~]&iQ<!s/%jQ<1!s/$kQ<0!s/$lQ;!wU$;mQ;}!s/$nQ;|!s/$oQ;{!s/$pQ;z!s/$qQ;y!s/$rQ;x!s/$sQ;w!s/$tQ;v!~f$uQ4!#m['R!~f?!~h3R!~hB!'me+ifc!z1$f[!yk$!~h+P!~h/Q!~\-Q!~hL4S!~D0`fO!#H/,f0!&X0'0!sZ,n21!&XF'110!&'m%!sF01!sF11!sF20!sFB1!sF~!sF~!sFL0!sFb!t-]!s+$u!s+$[Q9Ge!&od/!s$/i2y3Hms!yF$y!yL%i2z4__rc!s4$z!sj$yi2{4Hin!%&h${f1f0O2!tn+!/lW%0!tL'7i2|3Hfr!s3$|!sSE}2H!'wD$}!sRC!s+$5!sL'0!sL-!&3B$!u%$ti2~5Hacc!uL%~i304Hac!uF$30i314Hsok!s4$1i323Hfb!s3$2i333Hv!s3%3i345Hpin!sk$34i354Hsc!t0$35i363Hs!sx%6i373R1!s@%7i383R27!s3$8i392R2!s2$9!%a,W1f!%{>-c!%Qr3!,UK$d!,UK8d!,UK^b!,UK7f!,UK<f!,UKxe!&%`Fb!%a&Qei3:4L2!,+U$3:i3;4L2!,'C$3;!zB+0!zn:3<4L208!sT$<!zJ7!sT1=4L2!s4%3=!sTE>4L19!tw$3>!|HD3?4L18!u<%?!t&E@4L17!u\%@!t&EA4L16!u\%A!sTEB4L16!u\%B!tXEC4L1!,07$3C!sTED4L1!,/E$3D!tXEE4L10!v2%E!t&EF3L9!v1%F!t%?2!sS$G3HHI!~,$Gi3H3Hfl!s3$Hi3I3HFK!s3$Ii3J3HKF!s3$Ji3K3HIN!t/$Ki3L4HOUT!s4$L!tj+!y~<M5Hstrm!sU$M!uAEN3HPB!sS$N!sSEO3HHD!sS$O!sSEP3HPV!sS$P!sSEQ2HW!sR$Q!sRER2HS!sR$R!sRES3Hsp!sS$S!sS?!wp%T3HHP!sS$Ti3U4H!{^'U!w<EV4HSPL!sT$V!sTEW4HFRM!sT$W!sTEX3HAF!sS$X!sS=!#8xTf!%r|'f<!%Zb0!0'b+Q!0']/Q1Uf;O1O3S<3Q!,{s%XO1!0'D@!#9h$f=!#9e4f=!#9bZQ!0%t3!te&4!#9w3f!%sx9f!%su+!0$s&<!sJ%!'l[$!0$D'?O3Q!/~Ut!%tDCQ<4!#:>,!/~J@!y?$!#:P8Y3Hst!yR$Yi3Z2Ns!s2$Z!z3E[4HREG!sT$[i3\4HAF!~X%\i3]3HDI!s3$]i3^1X!s1$^i3_1!#3}$_i3`2m1!s2$`i3a5regs!#7_$ai3b4reg!tV%bg02i<!#@F$!xoB!w%QE!y5$!05C00O!0%0-0O1!vG%3^Q1U!sU$X!'_z$!s2$AQ1~!s5%!s+%ODeo").
Qed.

(** * D_EX, status = 69: the EXTRA test falls through to EXTRA's body *)
Lemma ext_stg : STMT D_EX (fun X => ds_status X = EXTRA_STATE /\ True) stg_id (fun _ => D_EXB) (fun _ _ => True).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG (E69 & _). unfold EXTRA_STATE in E69.
  cbn [stg_id fst snd].
  destruct HAFD as (HAF & HFRM & HSPL & H176 & HHP).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  unfold HIGHMEM_LO, DEFL_FR6a in *.
  dreg_at HREG (2%bv : reg) (sp - 336) R2. dreg_at HREG (27%bv : reg) S R27.
  dreg_at HREG (10%bv : reg) (ds_status X) R10. rewrite E69 in R10.
  run_gen dxCA ([(10, ELit 69); (27, EVar 32%nat); (2, EVar 33%nat)]) 6%nat [false] ([] : list (option expr))
    ([] : bounds) ([] : list Z).
  all: try solve [spill_rdD].
  post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
Qed.

(** * D_HT (zlib 1.4, a0 = shadow(S + 8)): the status's shadow byte (zero: the state's shadow, AF), S + 8 from SP + 184,
    the status, then the three tests; on the way to NAME / the block part s5 = S + 76 from SP + 32 (+0x14c8) *)
Lemma ht_stg : STMT D_HT (fun X => ds_status X <> EXTRA_STATE /\ P_STA X) stg_id nx_ht (fun _ _ => True).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG (_ & Hst). unfold P_STA in Hst.
  cbn [stg_id fst snd].
  destruct HAFD as (HAF & HFRM & HSPL & H176 & HHP).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _).
  pose proof (ds6a_status _ _ _ _ Hsc) as C8. unfold cell in C8.
  pose proof HAF as (_ & SSS & _). unfold ds6_SIZE in SSS.
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1.
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP. unfold HIGHMEM_LO, DEFL_FR6a in *.
  open_spld HSPL.
  pose proof (proj1 H176 eq_refl) as (L152 & L32). unfold cell in L152, L32.
  unfold DEFL_FR6a in *.
  dreg_at HREG (2%bv : reg) (sp - 336) R2. dreg_at HREG (27%bv : reg) S R27.
  dreg_at HREG (10%bv : reg) ((S + 8) / 2 ^ 3 + 2147450880) R10.
  unfold nx_ht, HCRC_STATE, COMMENT_STATE, NAME_STATE.
  destruct (Z.eqb_spec (ds_status X) 103) as [E1|N1];
    [|destruct (Z.eqb_spec (ds_status X) 91) as [E2|N2];
      [|destruct (Z.eqb_spec (ds_status X) 73) as [E3|N3]]].
  - run_gen dhCA ([(2, EVar 33%nat); (27, EVar 32%nat);
                   (10, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]) 10%nat [true; true]
      [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8)); RVal (EVar 36%nat)] [(36%nat, 2 ^ 31)] [ds_status X].
    all: try solve [spill_rdD].
    post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
  - run_gen dhCA ([(2, EVar 33%nat); (27, EVar 32%nat);
                   (10, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]) 10%nat [true; false; true]
      [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8)); RVal (EVar 36%nat)] [(36%nat, 2 ^ 31)] [ds_status X].
    all: try solve [spill_rdD].
    post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
  - run_gen dhCA ([(2, EVar 33%nat); (27, EVar 32%nat);
                   (10, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]) 14%nat
      [true; false; false; false]
      [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8)); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 76))]
      [(36%nat, 2 ^ 31)] [ds_status X].
    all: try solve [spill_rdD].
    post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
  - run_gen dhCA ([(2, EVar 33%nat); (27, EVar 32%nat);
                   (10, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]) 14%nat
      [true; false; false; true]
      [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 8)); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 76))]
      [(36%nat, 2 ^ 31)] [ds_status X].
    all: try solve [spill_rdD].
    post_nostore HDI HAF HFRM HSPL H176 HHP HREG HR Hfr Hms.
Qed.

End Walk.
End FXG.
